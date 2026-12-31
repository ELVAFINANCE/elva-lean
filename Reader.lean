-- Reference model only. It describes how the bytes of a Solana message are read as one SOL transfer.
-- The SDK's `readTransfer` follows the same rules. test/reader.test.mjs compares the two.
namespace Elva.Reader

abbrev Bytes := List UInt8

-- The first n bytes and the rest, or nothing if there are too few.
def grab (n : Nat) (bs : Bytes) : Option (Bytes × Bytes) :=
  if n ≤ bs.length then some (bs.take n, bs.drop n) else none

-- A length: seven bits per byte, lowest first, up to 65,535 and only in its shortest form.
def size : Bytes → Option (Nat × Bytes)
  | [] => none
  | a :: r =>
    if a.toNat < 128 then some (a.toNat, r) else
    match r with
    | [] => none
    | b :: r =>
      if b.toNat = 0 then none else
      if b.toNat < 128 then some (a.toNat - 128 + b.toNat * 128, r) else
      match r with
      | [] => none
      | c :: r =>
        if c.toNat = 0 ∨ 4 ≤ c.toNat then none
        else some (a.toNat - 128 + (b.toNat - 128) * 128 + c.toNat * 16384, r)

def writeSize (n : Nat) : Bytes :=
  if n < 128 then [UInt8.ofNat n]
  else if n < 16384 then [UInt8.ofNat (n % 128 + 128), UInt8.ofNat (n / 128)]
  else [UInt8.ofNat (n % 128 + 128), UInt8.ofNat (n / 128 % 128 + 128), UInt8.ofNat (n / 16384)]

-- One instruction: which account is the program, which accounts it gets, and its data.
structure Step where
  program : UInt8
  accounts : Bytes
  data : Bytes

structure Message where
  versioned : Bool
  signers : UInt8
  readonlySigners : UInt8
  readonlyOthers : UInt8
  keys : List Bytes
  blockhash : Bytes
  steps : List Step

def readKeys : Nat → Bytes → Option (List Bytes × Bytes)
  | 0, bs => some ([], bs)
  | n + 1, bs => do
    let (k, bs) ← grab 32 bs
    let (ks, bs) ← readKeys n bs
    some (k :: ks, bs)

def readStep : Bytes → Option (Step × Bytes)
  | [] => none
  | p :: bs => do
    let (n, bs) ← size bs
    let (accounts, bs) ← grab n bs
    let (n, bs) ← size bs
    let (data, bs) ← grab n bs
    some (⟨p, accounts, data⟩, bs)

def readSteps : Nat → Bytes → Option (List Step × Bytes)
  | 0, bs => some ([], bs)
  | n + 1, bs => do
    let (s, bs) ← readStep bs
    let (ss, bs) ← readSteps n bs
    some (s :: ss, bs)

-- A version 0 message ends with an empty list of lookup tables, and a legacy message with nothing.
def ending (versioned : Bool) : Bytes := if versioned then [0] else []

-- Everything after the version byte.
def readBody (versioned : Bool) : Bytes → Option Message
  | a :: b :: c :: bs => do
    let (n, bs) ← size bs
    let (keys, bs) ← readKeys n bs
    let (blockhash, bs) ← grab 32 bs
    let (n, bs) ← size bs
    let (steps, bs) ← readSteps n bs
    if bs = ending versioned then some ⟨versioned, a, b, c, keys, blockhash, steps⟩ else none
  | _ => none

def parse : Bytes → Option Message
  | [] => none
  | v :: bs =>
    if v.toNat < 128 then readBody false (v :: bs)
    else if v = 128 then readBody true bs else none

def Step.write (s : Step) : Bytes :=
  s.program :: (writeSize s.accounts.length ++ s.accounts ++ writeSize s.data.length ++ s.data)

def Message.write (m : Message) : Bytes :=
  (if m.versioned then [128] else []) ++ m.signers :: m.readonlySigners :: m.readonlyOthers ::
    (writeSize m.keys.length ++ m.keys.flatten ++ m.blockhash ++ writeSize m.steps.length ++
      (m.steps.map Step.write).flatten ++ ending m.versioned)

-- A number whose lowest byte comes first.
def number : Bytes → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * number bs

def systemProgram : Bytes := List.replicate 32 0
-- ComputeBudget111111111111111111111111111111
def computeBudget : Bytes :=
  [3, 6, 70, 111, 229, 33, 23, 50, 255, 236, 173, 186, 114, 195, 155, 231,
   188, 140, 229, 187, 197, 247, 18, 107, 44, 67, 155, 58, 64, 0, 0, 0]

inductive Kind where
  | transfer (sender recipient : UInt8) (lamports : Nat)
  | unitLimit (units : Nat)
  | unitPrice (microLamports : Nat)

-- What an instruction does. Anything that isn't listed here is refused.
def kind (keys : List Bytes) (s : Step) : Option Kind :=
  if keys[s.program.toNat]? = some systemProgram then
    match s.accounts, s.data with
    | [a, b], 2 :: 0 :: 0 :: 0 :: amount => if amount.length = 8 then some (.transfer a b (number amount)) else none
    | _, _ => none
  else if keys[s.program.toNat]? = some computeBudget then
    match s.data with
    | 2 :: units => if units.length = 4 then some (.unitLimit (number units)) else none
    | 3 :: price => if price.length = 8 then some (.unitPrice (number price)) else none
    | _ => none
  else none

structure Transfer where
  sender : Bytes
  recipient : Bytes
  lamports : Nat
  priorityFee : Nat

-- What was found so far. Each kind of instruction may appear once.
structure Found where
  transfer : Option (UInt8 × UInt8 × Nat) := none
  units : Option Nat := none
  price : Option Nat := none

def add (f : Found) : Kind → Option Found
  | .transfer a b n => if f.transfer.isNone then some { f with transfer := some (a, b, n) } else none
  | .unitLimit n => if f.units.isNone then some { f with units := some n } else none
  | .unitPrice n => if f.price.isNone then some { f with price := some n } else none

def collect (keys : List Bytes) : Found → List Step → Option Found
  | f, [] => some f
  | f, s :: ss => do
    let k ← kind keys s
    let f ← add f k
    collect keys f ss

def fee (f : Found) : Nat := (f.price.getD 0 * f.units.getD 1400000 + 999999) / 1000000

-- The accounts are in order: one signer that pays, then writable accounts, then read-only ones.
def Sound (m : Message) : Prop :=
  m.signers = 1 ∧ m.readonlySigners = 0 ∧ 1 + m.readonlyOthers.toNat ≤ m.keys.length ∧ m.keys.Nodup ∧
  ∀ s ∈ m.steps, s.program ≠ 0 ∧ ∀ a ∈ s.accounts, a.toNat < m.keys.length

instance (m : Message) : Decidable (Sound m) := by unfold Sound; infer_instance

def decide (limit : Nat) (m : Message) : Option Transfer :=
  if Sound m then
    match collect m.keys {} m.steps with
    | some f =>
      match f.transfer with
      | some (a, b, n) =>
        if a = 0 ∧ b.toNat + m.readonlyOthers.toNat < m.keys.length ∧ fee f ≤ limit then
          match m.keys[0]?, m.keys[b.toNat]? with
          | some sender, some recipient => some ⟨sender, recipient, n, fee f⟩
          | _, _ => none
        else none
      | none => none
    | none => none
  else none

-- The whole reader.
def read (limit : Nat) (bs : Bytes) : Option Transfer := (parse bs).bind (decide limit)

-- Reading, step by step.

theorem grab_all {n : Nat} {bs x r : Bytes} (h : grab n bs = some (x, r)) : bs = x ++ r ∧ x.length = n := by
  unfold grab at h
  split at h
  · rename_i le
    cases h
    exact ⟨(List.take_append_drop n bs).symm, List.length_take_of_le le⟩
  · contradiction

theorem byte_eq {a : UInt8} {n : Nat} (h : a.toNat = n) : UInt8.ofNat n = a := by
  subst h; exact UInt8.ofNat_toNat

theorem shortest_length_only {bs rest : Bytes} {n : Nat} (h : size bs = some (n, rest)) :
    bs = writeSize n ++ rest := by
  unfold size at h
  split at h
  · contradiction
  rename_i a r
  have ha := a.toNat_lt
  split at h
  · rename_i lt
    cases h
    simp [writeSize, lt]
  split at h
  · contradiction
  rename_i b r
  have hb := b.toNat_lt
  split at h
  · contradiction
  split at h
  · cases h
    have n1 : ¬ (a.toNat - 128 + b.toNat * 128 < 128) := by omega
    have n2 : a.toNat - 128 + b.toNat * 128 < 16384 := by omega
    simp only [writeSize, n1, n2, if_true, if_false]
    rw [byte_eq (a := a) (by omega), byte_eq (a := b) (by omega)]
    rfl
  split at h
  · contradiction
  rename_i c r
  split at h
  · contradiction
  · cases h
    have n1 : ¬ (a.toNat - 128 + (b.toNat - 128) * 128 + c.toNat * 16384 < 128) := by omega
    have n2 : ¬ (a.toNat - 128 + (b.toNat - 128) * 128 + c.toNat * 16384 < 16384) := by omega
    simp only [writeSize, n1, n2, if_false]
    rw [byte_eq (a := a) (by omega), byte_eq (a := b) (by omega), byte_eq (a := c) (by omega)]
    rfl

theorem readKeys_all {n : Nat} {bs r : Bytes} {ks : List Bytes} (h : readKeys n bs = some (ks, r)) :
    bs = ks.flatten ++ r ∧ ks.length = n := by
  induction n generalizing bs ks with
  | zero => cases h; simp
  | succ n ih =>
    simp only [readKeys, Option.bind_eq_bind, Option.bind_eq_some, Prod.exists] at h
    obtain ⟨k, r1, h1, ks', r2, h2, h3⟩ := h
    cases h3
    obtain ⟨e1, _⟩ := grab_all h1
    obtain ⟨e2, l2⟩ := ih h2
    simp [e1, e2, l2]

theorem readStep_all {bs r : Bytes} {s : Step} (h : readStep bs = some (s, r)) : bs = s.write ++ r := by
  cases bs with
  | nil => contradiction
  | cons p bs =>
    simp only [readStep, Option.bind_eq_bind, Option.bind_eq_some, Prod.exists] at h
    obtain ⟨n1, r1, h1, acc, r2, h2, n2, r3, h3, dat, r4, h4, h5⟩ := h
    cases h5
    obtain ⟨e2, l2⟩ := grab_all h2
    obtain ⟨e4, l4⟩ := grab_all h4
    subst l2 l4
    rw [shortest_length_only h1, e2, shortest_length_only h3, e4]
    simp [Step.write]

theorem readSteps_all {n : Nat} {bs r : Bytes} {ss : List Step} (h : readSteps n bs = some (ss, r)) :
    bs = (ss.map Step.write).flatten ++ r ∧ ss.length = n := by
  induction n generalizing bs ss with
  | zero => cases h; simp
  | succ n ih =>
    simp only [readSteps, Option.bind_eq_bind, Option.bind_eq_some, Prod.exists] at h
    obtain ⟨k, r1, h1, ks', r2, h2, h3⟩ := h
    cases h3
    obtain ⟨e2, l2⟩ := ih h2
    simp [readStep_all h1, e2, l2]

theorem readBody_all {v : Bool} {bs : Bytes} {m : Message} (h : readBody v bs = some m) :
    (if v then [128] else []) ++ bs = m.write := by
  unfold readBody at h
  split at h
  · rename_i a b c bs
    simp only [Option.bind_eq_bind, Option.bind_eq_some, Prod.exists] at h
    obtain ⟨n1, r1, h1, ks, r2, h2, hash, r3, h3, n2, r4, h4, ss, r5, h5, h6⟩ := h
    split at h6
    · rename_i last
      cases h6
      obtain ⟨e2, l2⟩ := readKeys_all h2
      obtain ⟨e3, _⟩ := grab_all h3
      obtain ⟨e5, l5⟩ := readSteps_all h5
      subst l2 l5
      rw [shortest_length_only h1, e2, e3, shortest_length_only h4, e5, last]
      simp [Message.write]
    · contradiction
  · contradiction

-- The rules.

-- Nothing is hidden: what was read, written down again, is every byte of the message.
theorem every_byte_accounted_for {bs : Bytes} {m : Message} (h : parse bs = some m) : m.write = bs := by
  unfold parse at h
  split at h
  · contradiction
  split at h
  · simpa using (readBody_all h).symm
  split at h
  · rename_i e
    subst e
    simpa using (readBody_all h).symm
  · contradiction

theorem one_form_only {a b : Bytes} {m : Message} (ha : parse a = some m) (hb : parse b = some m) : a = b :=
  (every_byte_accounted_for ha).symm.trans (every_byte_accounted_for hb)

-- The instruction s of message m pays exactly what t says.
def Pays (m : Message) (s : Step) (t : Transfer) : Prop :=
  m.keys[s.program.toNat]? = some systemProgram ∧ m.keys[0]? = some t.sender ∧
  ∃ (to : UInt8) (amount : Bytes), s.accounts = [0, to] ∧ s.data = [2, 0, 0, 0] ++ amount ∧ amount.length = 8 ∧
    number amount = t.lamports ∧ m.keys[to.toNat]? = some t.recipient ∧
    to.toNat + m.readonlyOthers.toNat < m.keys.length

-- The instruction only sets a limit or a price for computing.
def OnlyFees (m : Message) (s : Step) : Prop := m.keys[s.program.toNat]? = some computeBudget

theorem kind_transfer {keys : List Bytes} {s : Step} {a b : UInt8} {n : Nat} (h : kind keys s = some (.transfer a b n)) :
    keys[s.program.toNat]? = some systemProgram ∧ s.accounts = [a, b] ∧
      ∃ amount, s.data = [2, 0, 0, 0] ++ amount ∧ amount.length = 8 ∧ number amount = n := by
  unfold kind at h
  split at h
  · rename_i sys
    split at h
    · rename_i acc dat
      split at h
      · rename_i len
        cases h
        exact ⟨sys, acc, _, dat, len, rfl⟩
      · contradiction
    · contradiction
  · split at h
    · split at h <;> (try split at h) <;> first | contradiction | (cases h)
    · contradiction

theorem kind_other {keys : List Bytes} {s : Step} {k : Kind} (h : kind keys s = some k)
    (other : ∀ a b n, k ≠ .transfer a b n) : keys[s.program.toNat]? = some computeBudget := by
  unfold kind at h
  split at h
  · split at h
    · split at h
      · cases h; exact absurd rfl (other _ _ _)
      · contradiction
    · contradiction
  · split at h
    · assumption
    · contradiction

-- Once a transfer was found, only fee instructions can follow.
theorem collect_rest {keys : List Bytes} {ss : List Step} {f g : Found} {t : UInt8 × UInt8 × Nat}
    (have_ : f.transfer = some t) (h : collect keys f ss = some g) :
    g.transfer = some t ∧ ∀ s ∈ ss, keys[s.program.toNat]? = some computeBudget := by
  induction ss generalizing f with
  | nil => cases h; exact ⟨have_, by simp⟩
  | cons s ss ih =>
    simp only [collect, Option.bind_eq_bind, Option.bind_eq_some] at h
    obtain ⟨k, hk, f', hf, rest⟩ := h
    have keep : f'.transfer = some t ∧ ∀ a b n, k ≠ .transfer a b n := by
      cases k <;> simp only [add] at hf <;> split at hf <;> first
        | contradiction
        | (cases hf; simp_all)
    obtain ⟨e, all⟩ := ih keep.1 rest
    refine ⟨e, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact kind_other hk keep.2
    · exact all x hx

theorem collect_one {keys : List Bytes} {ss : List Step} {f g : Found} {t : UInt8 × UInt8 × Nat}
    (none_ : f.transfer = none) (h : collect keys f ss = some g) (found : g.transfer = some t) :
    ∃ before s after, ss = before ++ s :: after ∧ kind keys s = some (.transfer t.1 t.2.1 t.2.2) ∧
      ∀ x ∈ before ++ after, keys[x.program.toNat]? = some computeBudget := by
  induction ss generalizing f with
  | nil => cases h; simp_all
  | cons s ss ih =>
    simp only [collect, Option.bind_eq_bind, Option.bind_eq_some] at h
    obtain ⟨k, hk, f', hf, rest⟩ := h
    cases k with
    | transfer a b n =>
      simp only [add, none_, Option.isNone_none, if_true] at hf
      cases hf
      obtain ⟨e, all⟩ := collect_rest rfl rest
      rw [found] at e
      cases e
      exact ⟨[], s, ss, rfl, hk, by simpa using all⟩
    | unitLimit n =>
      have keep : f'.transfer = none := by
        simp only [add] at hf; split at hf <;> first | contradiction | (cases hf; exact none_)
      obtain ⟨before, x, after, e, kx, all⟩ := ih keep rest
      refine ⟨s :: before, x, after, by simp [e], kx, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact kind_other hk (by intros; simp)
      · exact all y hy
    | unitPrice n =>
      have keep : f'.transfer = none := by
        simp only [add] at hf; split at hf <;> first | contradiction | (cases hf; exact none_)
      obtain ⟨before, x, after, e, kx, all⟩ := ih keep rest
      refine ⟨s :: before, x, after, by simp [e], kx, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact kind_other hk (by intros; simp)
      · exact all y hy

theorem decide_facts {limit : Nat} {m : Message} {t : Transfer} (h : decide limit m = some t) :
    Sound m ∧ t.priorityFee ≤ limit ∧ ∃ before s after, m.steps = before ++ s :: after ∧ Pays m s t ∧
      ∀ x ∈ before ++ after, OnlyFees m x := by
  unfold decide at h
  split at h
  · rename_i sound
    split at h
    · rename_i f hf
      split at h
      · rename_i a b n ht
        split at h
        · rename_i ok
          split at h
          · rename_i sender recipient hs hr
            cases h
            obtain ⟨rfl, writable, cheap⟩ := ok
            obtain ⟨before, s, after, e, k, all⟩ := collect_one rfl hf ht
            obtain ⟨sys, acc, amount, dat, len, num⟩ := kind_transfer k
            exact ⟨sound, cheap, before, s, after, e, ⟨sys, hs, b, amount, acc, dat, len, num, hr, writable⟩, all⟩
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  · contradiction

-- Exactly one instruction moves money, and it pays what the reader says. All others only set fees.
theorem one_transfer_only {limit : Nat} {bs : Bytes} {t : Transfer} (h : read limit bs = some t) :
    ∃ (m : Message) (before : List Step) (s : Step) (after : List Step), m.write = bs ∧ m.steps = before ++ s :: after ∧ Pays m s t ∧
      ∀ x ∈ before ++ after, OnlyFees m x := by
  simp only [read, Option.bind_eq_some] at h
  obtain ⟨m, hm, hd⟩ := h
  obtain ⟨_, _, before, s, after, rest⟩ := decide_facts hd
  exact ⟨m, before, s, after, every_byte_accounted_for hm, rest⟩

-- The eight bytes of the amount are in the message, right after the four that say "transfer".
theorem amount_is_in_the_bytes {limit : Nat} {bs : Bytes} {t : Transfer} (h : read limit bs = some t) :
    ∃ before amount after, bs = before ++ [2, 0, 0, 0] ++ amount ++ after ∧ amount.length = 8 ∧
      number amount = t.lamports := by
  obtain ⟨m, xs, s, ys, e, steps, ⟨_, _, _, amount, _, dat, len, num, _⟩, _⟩ := one_transfer_only h
  refine ⟨(if m.versioned then [128] else []) ++ m.signers :: m.readonlySigners :: m.readonlyOthers ::
      (writeSize m.keys.length ++ m.keys.flatten ++ m.blockhash ++ writeSize m.steps.length ++
        (xs.map Step.write).flatten ++ s.program :: (writeSize s.accounts.length ++ s.accounts ++ writeSize s.data.length)),
    amount, (ys.map Step.write).flatten ++ ending m.versioned, ?_, len, num⟩
  rw [← e]
  simp [Message.write, steps, Step.write, dat]

theorem only_the_sender_signs {limit : Nat} {bs : Bytes} {t : Transfer} (h : read limit bs = some t) :
    ∃ m : Message, m.write = bs ∧ m.signers = 1 ∧ m.keys[0]? = some t.sender := by
  simp only [read, Option.bind_eq_some] at h
  obtain ⟨m, hm, hd⟩ := h
  obtain ⟨sound, _, _, _, _, _, pays, _⟩ := decide_facts hd
  exact ⟨m, every_byte_accounted_for hm, sound.1, pays.2.1⟩

theorem priority_fee_is_limited {limit : Nat} {bs : Bytes} {t : Transfer} (h : read limit bs = some t) :
    t.priorityFee ≤ limit := by
  simp only [read, Option.bind_eq_some] at h
  obtain ⟨_, _, hd⟩ := h
  exact (decide_facts hd).2.1

-- A reader that refuses everything would keep all rules above. This one accepts every plain payment.
def plain (sender recipient blockhash amount : Bytes) : Bytes :=
  [1, 0, 1, 3] ++ sender ++ recipient ++ systemProgram ++ blockhash ++ [1, 2, 2, 0, 1, 12, 2, 0, 0, 0] ++ amount

theorem grab_append {n : Nat} {x r : Bytes} (h : x.length = n) : grab n (x ++ r) = some (x, r) := by
  subst h; simp [grab]

theorem plain_payment_accepted {limit : Nat} {sender recipient blockhash amount : Bytes}
    (s32 : sender.length = 32) (r32 : recipient.length = 32) (b32 : blockhash.length = 32) (a8 : amount.length = 8)
    (different : sender ≠ recipient) (notSender : sender ≠ systemProgram) (notRecipient : recipient ≠ systemProgram) :
    read limit (plain sender recipient blockhash amount) = some ⟨sender, recipient, number amount, 0⟩ := by
  have p32 : systemProgram.length = 32 := by simp [systemProgram]
  have whole : grab 12 (2 :: 0 :: 0 :: 0 :: amount) = some (2 :: 0 :: 0 :: 0 :: amount, []) := by
    have := grab_append (n := 12) (x := 2 :: 0 :: 0 :: 0 :: amount) (r := []) (by simp [a8])
    simpa using this
  have parsed : parse (plain sender recipient blockhash amount) =
      some ⟨false, 1, 0, 1, [sender, recipient, systemProgram], blockhash, [⟨2, [0, 1], 2 :: 0 :: 0 :: 0 :: amount⟩]⟩ := by
    have two : ∀ r : Bytes, grab 2 (0 :: 1 :: r) = some ([0, 1], r) := by intro r; simp [grab]
    simp [plain, parse, readBody, ending, size, readKeys, readSteps, readStep, List.append_assoc,
      grab_append s32, grab_append r32, grab_append p32, grab_append b32, two, whole]
  have sound : Sound ⟨false, 1, 0, 1, [sender, recipient, systemProgram], blockhash, [⟨2, [0, 1], 2 :: 0 :: 0 :: 0 :: amount⟩]⟩ := by
    simp [Sound, different, notSender, notRecipient]
  simp [read, parsed, decide, sound, collect, kind, a8, add, fee]

end Elva.Reader
#print axioms Elva.Reader.shortest_length_only
#print axioms Elva.Reader.every_byte_accounted_for
#print axioms Elva.Reader.one_form_only
#print axioms Elva.Reader.one_transfer_only
#print axioms Elva.Reader.amount_is_in_the_bytes
#print axioms Elva.Reader.only_the_sender_signs
#print axioms Elva.Reader.priority_fee_is_limited
#print axioms Elva.Reader.plain_payment_accepted
