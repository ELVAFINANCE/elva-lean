-- Prints what the model reads from many good and damaged messages.
-- test/reader.test.mjs gives the same messages to the SDK's `readTransfer`.
import Reader
open Elva.Reader

def key (n : Nat) : Bytes := (List.range 32).map fun i => UInt8.ofNat (n * 40 + i + 1)
def le (count n : Nat) : Bytes := (List.range count).map fun i => UInt8.ofNat (n / 256 ^ i)
def pay (program from_ to : UInt8) (n : Nat) : Step := ⟨program, [from_, to], [2, 0, 0, 0] ++ le 8 n⟩

def twoKeys := [key 1, key 2, systemProgram]
def withFees := [key 1, key 2, systemProgram, computeBudget]
def bases : List Message := [
  ⟨false, 1, 0, 1, twoKeys, key 3, [pay 2 0 1 10000000]⟩,
  ⟨true, 1, 0, 1, twoKeys, key 3, [pay 2 0 1 2500000000]⟩,
  ⟨false, 1, 0, 2, withFees, key 3, [⟨3, [], 2 :: le 4 200000⟩, ⟨3, [], 3 :: le 8 1000⟩, pay 2 0 1 10000000]⟩,
  -- Two transfers, and the same fee instruction twice.
  ⟨false, 1, 0, 1, twoKeys, key 3, [pay 2 0 1 1, pay 2 0 1 2]⟩,
  ⟨false, 1, 0, 2, withFees, key 3, [⟨3, [], 2 :: le 4 1⟩, ⟨3, [], 2 :: le 4 2⟩, pay 2 0 1 1]⟩,
  -- A length that needs two bytes.
  ⟨false, 1, 0, 2, withFees, key 3, [⟨3, List.replicate 130 0, 2 :: le 4 1⟩, pay 2 0 1 1]⟩,
  -- A program that the reader doesn't know.
  ⟨false, 1, 0, 2, [key 1, key 2, systemProgram, key 4], key 3, [pay 2 0 1 1, ⟨3, [0], [1, 2, 3]⟩]⟩]

def hex (bs : Bytes) : String :=
  let digit (n : Nat) := "0123456789abcdef".get ⟨n⟩
  String.join (bs.map fun b => String.mk [digit (b.toNat / 16), digit (b.toNat % 16)])

-- Damage at one place. The test does the same to the same bytes.
def ops : List (String × (Bytes → Nat → Bytes)) :=
  ([0, 1, 2, 3, 4, 127, 128, 129, 255].map fun (v : Nat) =>
    (s!"set {v}", fun bs at_ => bs.take at_ ++ UInt8.ofNat v :: bs.drop (at_ + 1))) ++
  ([0, 1, 128, 129].map fun (v : Nat) => (s!"insert {v}", fun bs at_ => bs.take at_ ++ UInt8.ofNat v :: bs.drop at_)) ++
  [("delete", fun bs at_ => bs.take at_ ++ bs.drop (at_ + 1)),
   ("cut", fun bs at_ => bs.take at_),
   ("longer 1", fun bs at_ => bs.take at_ ++ UInt8.ofNat (bs[at_]!.toNat % 128 + 128) :: 0 :: bs.drop (at_ + 1)),
   ("longer 2", fun bs at_ => bs.take at_ ++ UInt8.ofNat (bs[at_]!.toNat % 128 + 128) :: 128 :: 0 :: bs.drop (at_ + 1)),
   ("repeat 32", fun bs at_ => bs.take (at_ + 32) ++ (bs.drop at_).take 32 ++ bs.drop (at_ + 64))]

def answer (bs : Bytes) : String := match read 100000 bs with
  | none => "null"
  | some t => s!"[\"{hex t.sender}\",\"{hex t.recipient}\",\"{t.lamports}\",\"{t.priorityFee}\"]"

def main : IO Unit := do
  for (m, i) in bases.zipIdx do
    let bs := m.write
    IO.println s!"[{i},\"{hex bs}\",{answer bs}]"
    let head := if m.versioned then 5 else 4
    let blocks := head + 32 * (m.keys.length + 1)
    for at_ in [0:bs.length] do
      -- Inside an address one place is as good as another.
      if at_ < head ∨ blocks ≤ at_ ∨ (at_ - head) % 32 = 0 then
        for (name, change) in ops do
          IO.println s!"[{i},\"{name}\",{at_},{answer (change bs at_)}]"
    -- Bytes after the end.
    for v in [0, 1, 128] do IO.println s!"[{i},\"insert {v}\",{bs.length},{answer (bs ++ [UInt8.ofNat v])}]"
