-- Reference model only. Inputs are normalized by the caller.
-- It describes when a payment settles a merchant order. Times are Unix seconds.
namespace Elva

structure Order where
  id : Nat
  lamports : Nat
  recipient : String
  expiresAt : Nat

structure Transfer where
  signature : String
  lamports : Nat
  recipient : String
  finalized : Bool
  successful : Bool
  -- The time in Solana's block, if Solana reports one.
  blockTime : Option Nat

-- The server's own record that it accepted a signed transaction for an order.
-- It is written before the transaction is sent to Solana.
structure Submission where
  orderId : Nat
  signature : String
  acceptedAt : Nat

-- Each entry records (order ID, transaction signature).
abbrev Ledger := List (Nat × String)

-- A payment that was submitted in time must be in a block within this many seconds.
def settlementWindow : Nat := 180

-- When the payment was made. Without a block time, the moment the server saw
-- the finalized payment is used. That is never earlier than the payment.
def Transfer.paidAt (t : Transfer) (seen : Nat) : Nat := t.blockTime.getD seen

-- Evidence of a timely submission of exactly this transaction for exactly this order.
def covers (s : Submission) (o : Order) (t : Transfer) (seen : Nat) : Prop :=
  s.orderId = o.id ∧ s.signature = t.signature ∧
  s.acceptedAt < o.expiresAt ∧ t.paidAt seen < s.acceptedAt + settlementWindow

instance (s : Submission) (o : Order) (t : Transfer) (seen : Nat) :
    Decidable (covers s o t seen) := by unfold covers; infer_instance

-- Paid before expiry, or covered by a timely submission.
def inTime (s : Option Submission) (o : Order) (t : Transfer) (seen : Nat) : Prop :=
  t.paidAt seen < o.expiresAt ∨ ∃ r ∈ s, covers r o t seen

instance (s : Option Submission) (o : Order) (t : Transfer) (seen : Nat) :
    Decidable (inTime s o t seen) := by
  unfold inTime; cases s <;> simp <;> infer_instance

def settle (l : Ledger) (s : Option Submission) (o : Order) (t : Transfer)
    (seen : Nat) : Option Ledger :=
  if o.id ∉ l.map Prod.fst ∧ t.signature ∉ l.map Prod.snd ∧
     t.lamports = o.lamports ∧ t.recipient = o.recipient ∧
     inTime s o t seen ∧ t.finalized = true ∧ t.successful = true then
    some ((o.id, t.signature) :: l)
  else none

variable {l next : Ledger} {s : Option Submission} {o : Order} {t : Transfer} {seen : Nat}

theorem no_double_settlement (h : settle l s o t seen = some next)
    (later : Ledger) (record : Option Submission) (other : Transfer) (time : Nat) :
    settle (later ++ next) record o other time = none := by
  unfold settle at h ⊢
  split at h
  · cases h
    simp
  · contradiction

theorem no_transaction_replay (h : settle l s o t seen = some next)
    (later : Ledger) (record : Option Submission) (other : Order) (time : Nat) :
    settle (later ++ next) record other t time = none := by
  unfold settle at h ⊢
  split at h
  · cases h
    simp
  · contradiction

theorem exact_payment_amount (h : settle l s o t seen = some next) :
    t.lamports = o.lamports := by
  unfold settle at h
  split at h
  · rename_i ok
    exact ok.2.2.1
  · contradiction

theorem correct_recipient (h : settle l s o t seen = some next) :
    t.recipient = o.recipient := by
  unfold settle at h
  split at h
  · rename_i ok
    exact ok.2.2.2.1
  · contradiction

theorem expired_order_rejected (late : o.expiresAt ≤ t.paidAt seen)
    (uncovered : ∀ r ∈ s, ¬ covers r o t seen) :
    settle l s o t seen = none := by
  have : ¬ inTime s o t seen := by
    rintro (early | ⟨r, mem, cov⟩)
    · exact Nat.not_lt.mpr late early
    · exact uncovered r mem cov
  simp [settle, this]

theorem settlement_requires_finality (h : settle l s o t seen = some next) :
    t.finalized = true ∧ t.successful = true := by
  unfold settle at h
  split at h
  · rename_i ok
    exact ok.2.2.2.2.2
  · contradiction

-- The theorems below pin down the time rule from every side.

theorem settled_only_in_time (h : settle l s o t seen = some next) :
    inTime s o t seen := by
  unfold settle at h
  split at h
  · rename_i ok
    exact ok.2.2.2.2.1
  · contradiction

theorem expiry_second_rejected (atExpiry : t.paidAt seen = o.expiresAt) :
    settle l none o t seen = none :=
  expired_order_rejected (Nat.le_of_eq atExpiry.symm) (by simp)

theorem late_submission_never_covers {r : Submission} (late : o.expiresAt ≤ r.acceptedAt) :
    ¬ covers r o t seen :=
  fun cov => Nat.not_lt.mpr late cov.2.2.1

theorem settlement_window_is_a_limit (h : settle l s o t seen = some next) :
    t.paidAt seen < o.expiresAt + settlementWindow := by
  rcases settled_only_in_time h with early | ⟨r, _, cov⟩
  · exact Nat.lt_of_lt_of_le early (Nat.le_add_right _ _)
  · exact Nat.lt_trans cov.2.2.2 (Nat.add_lt_add_right cov.2.2.1 _)

theorem check_time_is_irrelevant {b : Nat} (known : t.blockTime = some b) (again : Nat) :
    settle l s o t seen = settle l s o t again := by
  have same : inTime s o t seen ↔ inTime s o t again := by
    simp only [inTime, covers, Transfer.paidAt, known, Option.getD_some]
  simp only [settle, same]

theorem timely_payment_settles
    (freshOrder : o.id ∉ l.map Prod.fst) (freshPayment : t.signature ∉ l.map Prod.snd)
    (amount : t.lamports = o.lamports) (recipient : t.recipient = o.recipient)
    (time : inTime s o t seen) (final : t.finalized = true) (success : t.successful = true) :
    settle l s o t seen = some ((o.id, t.signature) :: l) := by
  unfold settle
  exact if_pos ⟨freshOrder, freshPayment, amount, recipient, time, final, success⟩

-- Positive witnesses guard against a model that rejects everything.
example : settle [] none ⟨1, 10000000, "shop", 60⟩
    ⟨"tx", 10000000, "shop", true, true, some 59⟩ 5000 = some [(1, "tx")] :=
  timely_payment_settles (by simp) (by simp) rfl rfl (Or.inl (by decide)) rfl rfl
example : settle [] (some ⟨1, "tx", 59⟩) ⟨1, 10000000, "shop", 60⟩
    ⟨"tx", 10000000, "shop", true, true, some 75⟩ 5000 = some [(1, "tx")] :=
  timely_payment_settles (by simp) (by simp) rfl rfl
    (Or.inr ⟨_, rfl, rfl, rfl, by decide, by decide⟩) rfl rfl

end Elva
#print axioms Elva.no_double_settlement
#print axioms Elva.no_transaction_replay
#print axioms Elva.exact_payment_amount
#print axioms Elva.correct_recipient
#print axioms Elva.expired_order_rejected
#print axioms Elva.settlement_requires_finality
#print axioms Elva.settled_only_in_time
#print axioms Elva.expiry_second_rejected
#print axioms Elva.late_submission_never_covers
#print axioms Elva.settlement_window_is_a_limit
#print axioms Elva.check_time_is_irrelevant
#print axioms Elva.timely_payment_settles
