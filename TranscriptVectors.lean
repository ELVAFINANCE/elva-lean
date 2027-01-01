-- Prints how the model splits many good and damaged messages of every format.
-- test/transcript.test.mjs gives the same messages to the code of Transaction check.
import Transcript
open Elva.Reader Elva.Transcript

def key (n : Nat) : Bytes := (List.range 32).map fun i => UInt8.ofNat (n * 40 + i + 1)
def le (count n : Nat) : Bytes := (List.range count).map fun i => UInt8.ofNat (n / 256 ^ i)
def pay : Step := ⟨2, [0, 1], [2, 0, 0, 0] ++ le 8 10000000⟩
def give : Step := ⟨3, [1, 0], [6, 2, 1] ++ key 4⟩
def four := [key 1, key 2, systemProgram, key 5]

def bases : List Elva.Transcript.Message := [
  .old ⟨false, ⟨1, 0, 2⟩, four, key 3, 2, [pay, give], []⟩,
  .old ⟨true, ⟨1, 0, 2⟩, four, key 3, 1, [pay], []⟩,
  -- Accounts 4 to 6 come from lookup tables.
  .old ⟨true, ⟨1, 0, 2⟩, four, key 3, 2, [pay, ⟨3, [4, 5, 6], [9]⟩], [⟨key 5, [7, 8], []⟩, ⟨key 4, [], [200]⟩]⟩,
  -- Two signers, one of them read-only, and a length that needs two bytes.
  .old ⟨false, ⟨2, 1, 1⟩, [key 1, key 2, key 4], key 3, 1, [⟨2, List.replicate 130 1, [1, 2]⟩], []⟩,
  .new ⟨⟨1, 0, 2⟩, [0, 0, 0, 0], key 3, 1, four, [], [pay]⟩,
  .new ⟨⟨1, 0, 2⟩, [31, 0, 0, 0], key 3, 2, four, [le 8 5000, le 4 200000, le 4 65536, le 4 32768], [pay, give]⟩,
  .new ⟨⟨2, 1, 1⟩, [4, 0, 0, 0], key 3, 2, [key 1, key 2, key 4], [le 4 1], [⟨2, [], List.replicate 300 7⟩, ⟨2, [0, 1, 2], []⟩]⟩,
  -- No steps at all.
  .new ⟨⟨1, 0, 0⟩, [3, 0, 0, 0], key 3, 0, [key 1], [le 8 1], []⟩]

def hex (bs : Bytes) : String :=
  let digit (n : Nat) := "0123456789abcdef".get ⟨n⟩
  String.join (bs.map fun b => String.mk [digit (b.toNat / 16), digit (b.toNat % 16)])

-- Damage at one place. The test does the same to the same bytes.
def ops : List (String × (Bytes → Nat → Bytes)) :=
  ([0, 1, 2, 3, 4, 31, 32, 127, 128, 129, 255].map fun (v : Nat) =>
    (s!"set {v}", fun bs at_ => bs.take at_ ++ UInt8.ofNat v :: bs.drop (at_ + 1))) ++
  ([0, 1, 128].map fun (v : Nat) => (s!"insert {v}", fun bs at_ => bs.take at_ ++ UInt8.ofNat v :: bs.drop at_)) ++
  [("delete", fun bs at_ => bs.take at_ ++ bs.drop (at_ + 1)),
   ("cut", fun bs at_ => bs.take at_),
   ("longer 1", fun bs at_ => bs.take at_ ++ UInt8.ofNat (bs[at_]!.toNat % 128 + 128) :: 0 :: bs.drop (at_ + 1)),
   ("repeat 32", fun bs at_ => bs.take (at_ + 32) ++ (bs.drop at_).take 32 ++ bs.drop (at_ + 64))]

def list (f : α → String) (xs : List α) : String := "[" ++ ",".intercalate (xs.map f) ++ "]"

-- The length of each part, and for each step its program, its accounts and the length of its data.
def answer (bs : Bytes) : String := match read bs with
  | none => "null"
  | some m => s!"[{list (fun p => s!"{p.length}") m.parts},{list (fun s => s!"[{s.program},\"{hex s.accounts}\",{s.data.length}]") m.steps}]"

def main : IO Unit := do
  for (m, i) in bases.zipIdx do
    let bs := m.parts.flatten
    IO.println s!"[{i},\"{hex bs}\",{answer bs}]"
    -- The first place of every part, and every place of the short ones.
    let mut from_ := 0
    for part in m.parts do
      for k in [0:part.length] do
        if k = 0 ∨ part.length < 24 then
          for (name, change) in ops do
            IO.println s!"[{i},\"{name}\",{from_ + k},{answer (change bs (from_ + k))}]"
      from_ := from_ + part.length
    for v in [0, 1, 128] do IO.println s!"[{i},\"insert {v}\",{bs.length},{answer (bs ++ [UInt8.ofNat v])}]"
