-- Prints what the model decides for every combination of its conditions.
-- test/conformance.test.mjs gives the same cases to the real payment code.
import Elva
open Elva

def order : Order := ⟨1, 1000, "shop", 60⟩

-- (block time, second in which the server looks). `none`: Solana reports no block time.
def times : List (Option Nat × Nat) :=
  [(some 59, 59), (some 59, 5000), (some 60, 60), (some 60, 5000), (some 61, 5000),
   (some 238, 5000), (some 239, 5000), (none, 59), (none, 60), (none, 238), (none, 239)]

-- No record, a timely one, one from the expiry second, and one for another transaction.
def records : List (Option Submission) :=
  [none, some ⟨1, "tx", 59⟩, some ⟨1, "tx", 60⟩, some ⟨1, "else", 59⟩]

def opt : Option Nat → String
  | none => "null"
  | some n => toString n

def main : IO Unit := do
  for orderUsed in [false, true] do
    for signatureUsed in [false, true] do
      for lamports in [999, 1000, 1001] do
        for recipient in ["shop", "other"] do
          for finalized in [false, true] do
            for successful in [false, true] do
              for (blockTime, seen) in times do
                for record in records do
                  let ledger : Ledger :=
                    (if orderUsed then [(1, "earlier")] else []) ++
                    (if signatureUsed then [(2, "tx")] else [])
                  let transfer : Transfer :=
                    ⟨"tx", lamports, recipient, finalized, successful, blockTime⟩
                  let accepted := (settle ledger record order transfer seen).isSome
                  let submitted := match record with
                    | none => "null,null"
                    | some r => s!"\"{r.signature}\",{r.acceptedAt}"
                  IO.println s!"[{orderUsed},{signatureUsed},{lamports},\"{recipient}\",{finalized},{successful},{opt blockTime},{seen},{submitted},{accepted}]"
