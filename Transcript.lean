-- Reference model only. It describes how Transaction check splits any Solana message into parts:
-- legacy, version 0 with lookup tables, and version 1. test/transcript.test.mjs compares it with site/js/explain.js.
-- It says what the bytes are. What a program does with them isn't part of it.
import Reader
namespace Elva.Transcript
open Elva.Reader

def byte : Bytes → Option (UInt8 × Bytes)
  | [] => none
  | b :: bs => some (b, bs)

-- The same reader, n times.
def many (read : Bytes → Option (α × Bytes)) : Nat → Bytes → Option (List α × Bytes)
  | 0, bs => some ([], bs)
  | n + 1, bs => do
    let (x, bs) ← read bs
    let (xs, bs) ← many read n bs
    some (x :: xs, bs)

structure Header where
  signers : UInt8
  readonlySigners : UInt8
  readonlyOthers : UInt8

def Header.write (h : Header) : Bytes := [h.signers, h.readonlySigners, h.readonlyOthers]

def readHeader (bs : Bytes) : Option (Header × Bytes) := do
  let (a, bs) ← byte bs
  let (b, bs) ← byte bs
  let (c, bs) ← byte bs
  some (⟨a, b, c⟩, bs)

-- A lookup table: its address, and which of its entries the transaction uses.
structure Table where
  address : Bytes
  writable : Bytes
  readonly : Bytes

def Table.write (t : Table) : Bytes :=
  t.address ++ writeSize t.writable.length ++ t.writable ++ writeSize t.readonly.length ++ t.readonly

def readTable (bs : Bytes) : Option (Table × Bytes) := do
  let (address, bs) ← grab 32 bs
  let (n, bs) ← size bs
  let (writable, bs) ← grab n bs
  let (n, bs) ← size bs
  let (readonly, bs) ← grab n bs
  some (⟨address, writable, readonly⟩, bs)

-- Legacy and version 0. `announced` is the number of steps that the message claims to have.
structure Old where
  versioned : Bool
  header : Header
  keys : List Bytes
  blockhash : Bytes
  announced : Nat
  steps : List Step
  tables : List Table

def readOld (versioned : Bool) (bs : Bytes) : Option Old := do
  let (header, bs) ← readHeader bs
  let (n, bs) ← size bs
  let (keys, bs) ← many (grab 32) n bs
  let (blockhash, bs) ← grab 32 bs
  let (announced, bs) ← size bs
  let (steps, bs) ← many readStep announced bs
  if versioned then do
    let (n, bs) ← size bs
    let (tables, bs) ← many readTable n bs
    if bs = [] then some ⟨true, header, keys, blockhash, announced, steps, tables⟩ else none
  else if bs = [] then some ⟨false, header, keys, blockhash, announced, steps, []⟩ else none

def Old.parts (m : Old) : List Bytes :=
  (if m.versioned then [[128]] else []) ++ [m.header.write, writeSize m.keys.length] ++ m.keys ++
    [m.blockhash, writeSize m.announced] ++ m.steps.map Step.write ++
    (if m.versioned then writeSize m.tables.length :: m.tables.map Table.write else [])

-- Version 1 gives the lengths of all steps first, and then their accounts and data.
structure Lengths where
  program : UInt8
  accounts : UInt8
  low : UInt8
  high : UInt8

def Lengths.write (l : Lengths) : Bytes := [l.program, l.accounts, l.low, l.high]

def readLengths (bs : Bytes) : Option (Lengths × Bytes) := do
  let (a, bs) ← byte bs
  let (b, bs) ← byte bs
  let (c, bs) ← byte bs
  let (d, bs) ← byte bs
  some (⟨a, b, c, d⟩, bs)

def lengths (s : Step) : Lengths :=
  ⟨s.program, UInt8.ofNat s.accounts.length, UInt8.ofNat (s.data.length % 256), UInt8.ofNat (s.data.length / 256)⟩

def body (s : Step) : Bytes := s.accounts ++ s.data

def readBodies : List Lengths → Bytes → Option (List Step × Bytes)
  | [], bs => some ([], bs)
  | l :: ls, bs => do
    let (accounts, bs) ← grab l.accounts.toNat bs
    let (data, bs) ← grab (l.low.toNat + 256 * l.high.toNat) bs
    let (ss, bs) ← readBodies ls bs
    some (⟨l.program, accounts, data⟩ :: ss, bs)

-- Bits 0 and 1 stand for a priority fee of eight bytes. Bits 2, 3 and 4 stand for limits of four bytes each.
def bit (mask : Bytes) (n : Nat) : Bool := (mask.headD 0).toNat / 2 ^ n % 2 = 1

def settingSizes (mask : Bytes) : List Nat :=
  (if bit mask 0 then [8] else []) ++ (if bit mask 2 then [4] else []) ++
    (if bit mask 3 then [4] else []) ++ (if bit mask 4 then [4] else [])

def readSettings : List Nat → Bytes → Option (List Bytes × Bytes)
  | [], bs => some ([], bs)
  | n :: ns, bs => do
    let (v, bs) ← grab n bs
    let (vs, bs) ← readSettings ns bs
    some (v :: vs, bs)

structure New where
  header : Header
  mask : Bytes
  blockhash : Bytes
  announced : Nat
  keys : List Bytes
  settings : List Bytes
  steps : List Step

def readNew (bs : Bytes) : Option New := do
  let (header, bs) ← readHeader bs
  let (mask, bs) ← grab 4 bs
  let (blockhash, bs) ← grab 32 bs
  let (announced, bs) ← byte bs
  let (n, bs) ← byte bs
  let (keys, bs) ← many (grab 32) n.toNat bs
  let (settings, bs) ← readSettings (settingSizes mask) bs
  let (ls, bs) ← many readLengths announced.toNat bs
  let (steps, bs) ← readBodies ls bs
  if bs = [] then some ⟨header, mask, blockhash, announced.toNat, keys, settings, steps⟩ else none

def New.parts (m : New) : List Bytes :=
  [[129], m.header.write, m.mask, m.blockhash, [UInt8.ofNat m.announced], [UInt8.ofNat m.keys.length]] ++
    m.keys ++ m.settings ++ m.steps.map (fun s => (lengths s).write) ++ m.steps.map body

inductive Message where
  | old (m : Old)
  | new (m : New)

def Message.parts : Message → List Bytes
  | .old m => m.parts
  | .new m => m.parts

def Message.steps : Message → List Step
  | .old m => m.steps
  | .new m => m.steps

def Message.announced : Message → Nat
  | .old m => m.announced
  | .new m => m.announced

def Message.header : Message → Header
  | .old m => m.header
  | .new m => m.header

def Message.keys : Message → List Bytes
  | .old m => m.keys
  | .new m => m.keys

-- How many accounts a step can name: those in the message, and those that come from lookup tables.
def Message.accounts : Message → Nat
  | .old m => m.keys.length + (m.tables.map fun t => t.writable.length + t.readonly.length).sum
  | .new m => m.keys.length

def split : Bytes → Option Message
  | [] => none
  | v :: bs =>
    if v.toNat < 128 then (readOld false (v :: bs)).map .old
    else if v = 128 then (readOld true bs).map .old
    else if v = 129 then (readNew bs).map .new
    else none

-- The rules of version 1 about its settings and its size, signatures included.
def New.Fits (m : New) : Prop :=
  m.mask.drop 1 = [0, 0, 0] ∧ (m.mask.headD 0).toNat < 32 ∧ bit m.mask 0 = bit m.mask 1 ∧
  (bit m.mask 4 = true → number (m.settings.getLastD []) % 1024 = 0 ∧
    32768 ≤ number (m.settings.getLastD []) ∧ number (m.settings.getLastD []) ≤ 262144) ∧
  m.header.signers.toNat ≤ 12 ∧ m.keys.length ≤ 64 ∧ m.announced ≤ 64 ∧
  m.parts.flatten.length + 64 * m.header.signers.toNat ≤ 4096

def Message.Sound (m : Message) : Prop :=
  (m.header.readonlySigners.toNat < m.header.signers.toNat ∧
    m.header.signers.toNat + m.header.readonlyOthers.toNat ≤ m.keys.length ∧ m.keys.Nodup ∧
    ∀ s ∈ m.steps, s.program ≠ 0 ∧ s.program.toNat < m.keys.length ∧ ∀ a ∈ s.accounts, a.toNat < m.accounts) ∧
  match m with
  | .old _ => True
  | .new m => m.Fits

instance (m : New) : Decidable m.Fits := by unfold New.Fits; infer_instance
instance (m : Message) : Decidable m.Sound := by
  cases m <;> unfold Message.Sound <;> infer_instance

-- The whole reader.
def read (bs : Bytes) : Option Message := (split bs).bind fun m => if m.Sound then some m else none

-- From bytes to parts.

theorem byte_all {bs r : Bytes} {b : UInt8} (h : byte bs = some (b, r)) : bs = b :: r := by
  cases bs with
  | nil => contradiction
  | cons => cases h; rfl

theorem many_all {read : Bytes → Option (α × Bytes)} {write : α → Bytes}
    (one : ∀ {bs x r}, read bs = some (x, r) → bs = write x ++ r) {n : Nat} {bs r : Bytes} {xs : List α}
    (h : many read n bs = some (xs, r)) : bs = (xs.map write).flatten ++ r ∧ xs.length = n := by
  induction n generalizing bs xs with
  | zero => cases h; simp
  | succ n ih =>
    simp only [many, Option.bind_eq_bind, Option.bind_eq_some, Prod.exists] at h
    obtain ⟨x, r1, h1, xs', r2, h2, h3⟩ := h
    cases h3
    obtain ⟨e, l⟩ := ih h2
    simp [one h1, e, l]

theorem keys_all {n : Nat} {bs r : Bytes} {ks : List Bytes} (h : many (grab 32) n bs = some (ks, r)) :
    bs = ks.flatten ++ r ∧ ks.length = n := by
  simpa using many_all (write := id) (fun h => (grab_all h).1) h

theorem readHeader_all {bs r : Bytes} {h : Header} (e : readHeader bs = some (h, r)) : bs = h.write ++ r := by
  simp only [readHeader, Option.bind_eq_bind, Option.bind_eq_some, Prod.exists] at e
  obtain ⟨a, r1, h1, b, r2, h2, c, r3, h3, h4⟩ := e
  cases h4
  simp [byte_all h1, byte_all h2, byte_all h3, Header.write]

theorem readLengths_all {bs r : Bytes} {l : Lengths} (e : readLengths bs = some (l, r)) : bs = l.write ++ r := by
  simp only [readLengths, Option.bind_eq_bind, Option.bind_eq_some, Prod.exists] at e
  obtain ⟨a, r1, h1, b, r2, h2, c, r3, h3, d, r4, h4, h5⟩ := e
  cases h5
  simp [byte_all h1, byte_all h2, byte_all h3, byte_all h4, Lengths.write]

theorem readTable_all {bs r : Bytes} {t : Table} (e : readTable bs = some (t, r)) : bs = t.write ++ r := by
  simp only [readTable, Option.bind_eq_bind, Option.bind_eq_some, Prod.exists] at e
  obtain ⟨k, r1, h1, n, r2, h2, w, r3, h3, n', r4, h4, o, r5, h5, h6⟩ := e
  cases h6
  obtain ⟨e3, l3⟩ := grab_all h3
  obtain ⟨e5, l5⟩ := grab_all h5
  subst l3 l5
  rw [(grab_all h1).1, shortest_length_only h2, e3, shortest_length_only h4, e5]
  simp [Table.write]

theorem readBodies_all {ls : List Lengths} {bs r : Bytes} {ss : List Step} (h : readBodies ls bs = some (ss, r)) :
    bs = (ss.map body).flatten ++ r ∧ ss.map lengths = ls := by
  induction ls generalizing bs ss with
  | nil => cases h; simp
  | cons l ls ih =>
    simp only [readBodies, Option.bind_eq_bind, Option.bind_eq_some, Prod.exists] at h
    obtain ⟨a, r1, h1, d, r2, h2, ss', r3, h3, h4⟩ := h
    cases h4
    obtain ⟨e1, l1⟩ := grab_all h1
    obtain ⟨e2, l2⟩ := grab_all h2
    obtain ⟨e3, l3⟩ := ih h3
    have lo := l.low.toNat_lt
    have same : lengths ⟨l.program, a, d⟩ = l := by
      cases l
      simp only [lengths, l1, l2, Lengths.mk.injEq, true_and]
      refine ⟨byte_eq rfl, byte_eq ?_, byte_eq ?_⟩ <;> simp only at * <;> omega
    exact ⟨by simp [e1, e2, e3, body], by simp [same, l3]⟩

theorem readSettings_all {ns : List Nat} {bs r : Bytes} {vs : List Bytes} (h : readSettings ns bs = some (vs, r)) :
    bs = vs.flatten ++ r := by
  induction ns generalizing bs vs with
  | nil => cases h; simp
  | cons n ns ih =>
    simp only [readSettings, Option.bind_eq_bind, Option.bind_eq_some, Prod.exists] at h
    obtain ⟨v, r1, h1, vs', r2, h2, h3⟩ := h
    cases h3
    simp [(grab_all h1).1, ih h2]

theorem readOld_all {v : Bool} {bs : Bytes} {m : Old} (h : readOld v bs = some m) :
    (if v then [128] else []) ++ bs = m.parts.flatten ∧ m.steps.length = m.announced := by
  simp only [readOld, Option.bind_eq_bind, Option.bind_eq_some, Prod.exists] at h
  obtain ⟨hd, r1, h1, n, r2, h2, ks, r3, h3, hash, r4, h4, k, r5, h5, ss, r6, h6, h7⟩ := h
  obtain ⟨e3, l3⟩ := keys_all h3
  obtain ⟨e6, l6⟩ := many_all (write := Step.write) readStep_all h6
  subst l3
  cases v with
  | true =>
    simp only [if_true, Option.bind_eq_some, Prod.exists] at h7
    obtain ⟨n', r7, h7, ts, r8, h8, h9⟩ := h7
    obtain ⟨e8, l8⟩ := many_all (write := Table.write) readTable_all h8
    subst l8
    split at h9
    · rename_i last
      cases h9
      refine ⟨?_, l6⟩
      rw [readHeader_all h1, shortest_length_only h2, e3, (grab_all h4).1, shortest_length_only h5, e6,
        shortest_length_only h7, e8, last]
      simp [Old.parts]
    · contradiction
  | false =>
    simp only [Bool.false_eq_true, if_false] at h7
    split at h7
    · rename_i last
      cases h7
      refine ⟨?_, l6⟩
      rw [readHeader_all h1, shortest_length_only h2, e3, (grab_all h4).1, shortest_length_only h5, e6, last]
      simp [Old.parts]
    · contradiction

theorem readNew_all {bs : Bytes} {m : New} (h : readNew bs = some m) :
    129 :: bs = m.parts.flatten ∧ m.steps.length = m.announced := by
  simp only [readNew, Option.bind_eq_bind, Option.bind_eq_some, Prod.exists] at h
  obtain ⟨hd, r1, h1, mask, r2, h2, hash, r3, h3, k, r4, h4, n, r5, h5, ks, r6, h6, vs, r7, h7, ls, r8, h8,
    ss, r9, h9, h10⟩ := h
  split at h10
  · rename_i last
    cases h10
    obtain ⟨e6, l6⟩ := keys_all h6
    obtain ⟨e8, l8⟩ := many_all (write := Lengths.write) readLengths_all h8
    obtain ⟨e9, l9⟩ := readBodies_all h9
    subst l9
    refine ⟨?_, by simpa using l8⟩
    rw [readHeader_all h1, (grab_all h2).1, (grab_all h3).1, byte_all h4, byte_all h5, e6, readSettings_all h7, e8, e9, last]
    simp [New.parts, byte_eq l6.symm, Function.comp_def]
  · contradiction

theorem split_all {bs : Bytes} {m : Message} (h : split bs = some m) :
    m.parts.flatten = bs ∧ m.steps.length = m.announced := by
  unfold split at h
  split at h
  · contradiction
  split at h
  · simp only [Option.map_eq_some'] at h
    obtain ⟨o, ho, rfl⟩ := h
    have := readOld_all ho
    exact ⟨by simpa using this.1.symm, this.2⟩
  split at h
  · rename_i e
    subst e
    simp only [Option.map_eq_some'] at h
    obtain ⟨o, ho, rfl⟩ := h
    have := readOld_all ho
    exact ⟨by simpa using this.1.symm, this.2⟩
  split at h
  · rename_i e
    subst e
    simp only [Option.map_eq_some'] at h
    obtain ⟨o, ho, rfl⟩ := h
    have := readNew_all ho
    exact ⟨this.1.symm, this.2⟩
  · contradiction

theorem read_split {bs : Bytes} {m : Message} (h : read bs = some m) : split bs = some m ∧ m.Sound := by
  simp only [read, Option.bind_eq_some] at h
  obtain ⟨m', hm, hs⟩ := h
  split at hs
  · cases hs; exact ⟨hm, by assumption⟩
  · contradiction

-- The rules.

-- The parts, one after the other, are the whole message.
theorem every_byte_shown {bs : Bytes} {m : Message} (h : read bs = some m) : m.parts.flatten = bs :=
  (split_all (read_split h).1).1

-- Where part k begins, and whether it holds byte i.
def start (parts : List Bytes) (k : Nat) : Nat := (parts.take k).flatten.length
def Holds (parts : List Bytes) (k i : Nat) : Prop :=
  ∃ part, parts[k]? = some part ∧ start parts k ≤ i ∧ i < start parts k + part.length

theorem one_holder (parts : List Bytes) (i : Nat) (inside : i < parts.flatten.length) :
    ∃ k, Holds parts k i ∧ ∀ j, Holds parts j i → j = k := by
  induction parts generalizing i with
  | nil => simp at inside
  | cons p ps ih =>
    by_cases here : i < p.length
    · refine ⟨0, ⟨p, by simp, by simp [start], by simpa [start] using here⟩, ?_⟩
      rintro (_ | j) ⟨q, _, low, _⟩
      · rfl
      · simp [start] at low; omega
    · obtain ⟨k, ⟨q, hq, low, high⟩, only⟩ := ih (i - p.length) (by rw [List.flatten_cons, List.length_append] at inside; omega)
      refine ⟨k + 1, ⟨q, by simpa using hq, ?_, ?_⟩, ?_⟩
      · simp [start] at low ⊢; omega
      · simp [start] at high ⊢; omega
      · rintro (_ | j) ⟨q', hq', low', high'⟩
        · simp at hq'; subst hq'; simp [start] at high'; omega
        · have := only j ⟨q', by simpa using hq', by simp [start] at low' ⊢; omega, by simp [start] at high' ⊢; omega⟩
          omega

-- Each byte is in one part, and in no other.
theorem every_byte_once {bs : Bytes} {m : Message} (h : read bs = some m) (i : Nat) (inside : i < bs.length) :
    ∃ k, Holds m.parts k i ∧ ∀ j, Holds m.parts j i → j = k :=
  one_holder m.parts i (by rw [every_byte_shown h]; exact inside)

-- As many steps are shown as the message says it has.
theorem every_step_shown {bs : Bytes} {m : Message} (h : read bs = some m) : m.steps.length = m.announced :=
  (split_all (read_split h).1).2

theorem no_two_look_the_same {a b : Bytes} {m : Message} (ha : read a = some m) (hb : read b = some m) : a = b :=
  (every_byte_shown ha).symm.trans (every_byte_shown hb)

-- A step can't name an account that isn't listed, and the wallet that pays is never the program.
theorem every_account_listed {bs : Bytes} {m : Message} (h : read bs = some m) :
    ∀ s ∈ m.steps, s.program ≠ 0 ∧ s.program.toNat < m.keys.length ∧ ∀ a ∈ s.accounts, a.toNat < m.accounts :=
  (read_split h).2.1.2.2.2

-- The other direction: what fits the format is read. A reader that refuses everything would keep all rules above.

theorem size_write {n : Nat} {r : Bytes} (small : n ≤ 65535) : size (writeSize n ++ r) = some (n, r) := by
  have v (k : Nat) (h : k < 256) : (UInt8.ofNat k).toNat = k := by simp [UInt8.toNat_ofNat']; omega
  unfold writeSize
  split
  · rename_i lt
    simp [size, v n (by omega), lt]
  split
  · have a := v (n % 128 + 128) (by omega)
    have b := v (n / 128) (by omega)
    simp only [List.cons_append, List.nil_append, size, a, b]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    congr 2; omega
  · have a := v (n % 128 + 128) (by omega)
    have b := v (n / 128 % 128 + 128) (by omega)
    have c := v (n / 16384) (by omega)
    simp only [List.cons_append, List.nil_append, size, a, b, c]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    congr 2; omega

theorem many_write {read : Bytes → Option (α × Bytes)} {write : α → Bytes} {xs : List α} {r : Bytes}
    (one : ∀ x ∈ xs, ∀ r, read (write x ++ r) = some (x, r)) :
    many read xs.length ((xs.map write).flatten ++ r) = some (xs, r) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have rest := ih fun y hy => one y (List.mem_cons_of_mem _ hy)
    simp [many, one x List.mem_cons_self, rest]

theorem keys_write {ks : List Bytes} {r : Bytes} (all : ∀ k ∈ ks, k.length = 32) :
    many (grab 32) ks.length (ks.flatten ++ r) = some (ks, r) := by
  simpa using many_write (read := grab 32) (write := id) (r := r) fun k hk r => grab_append (all k hk)

def Step.Short (s : Step) : Prop := s.accounts.length ≤ 65535 ∧ s.data.length ≤ 65535

theorem step_write {s : Step} {r : Bytes} (h : Step.Short s) : readStep (s.write ++ r) = some (s, r) := by
  simp [readStep, Step.write, List.append_assoc, size_write h.1, size_write h.2, grab_append]

def Table.Fits (t : Table) : Prop := t.address.length = 32 ∧ t.writable.length ≤ 65535 ∧ t.readonly.length ≤ 65535

theorem table_write {t : Table} {r : Bytes} (h : t.Fits) : readTable (t.write ++ r) = some (t, r) := by
  simp [readTable, Table.write, List.append_assoc, grab_append h.1, size_write h.2.1, size_write h.2.2, grab_append]

theorem bodies_write {ss : List Step} {r : Bytes} (h : ∀ s ∈ ss, s.accounts.length ≤ 255 ∧ s.data.length ≤ 65535) :
    readBodies (ss.map lengths) ((ss.map body).flatten ++ r) = some (ss, r) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have rest := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨a, d⟩ := h s List.mem_cons_self
    have ea : (lengths s).accounts.toNat = s.accounts.length := by simp [lengths, UInt8.toNat_ofNat']; omega
    have ed : (lengths s).low.toNat + 256 * (lengths s).high.toNat = s.data.length := by
      simp [lengths, UInt8.toNat_ofNat']; omega
    simp [readBodies, body, List.append_assoc, ea, ed, grab_append, rest]
    rfl

theorem settings_write {ns : List Nat} {vs : List Bytes} {r : Bytes} (h : vs.map List.length = ns) :
    readSettings ns (vs.flatten ++ r) = some (vs, r) := by
  subst h
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [readSettings, List.append_assoc, grab_append, ih]

-- Every field has the length that the format gives it, and the number of steps is the true one.
def Message.WellFormed : Message → Prop
  | .old m => m.keys.length ≤ 65535 ∧ (∀ k ∈ m.keys, k.length = 32) ∧ m.blockhash.length = 32 ∧
      m.announced = m.steps.length ∧ m.steps.length ≤ 65535 ∧ (∀ s ∈ m.steps, Step.Short s) ∧
      m.tables.length ≤ 65535 ∧ (∀ t ∈ m.tables, t.Fits) ∧ (m.versioned = false → m.tables = [] ∧ m.header.signers.toNat < 128)
  | .new m => (∀ k ∈ m.keys, k.length = 32) ∧ m.blockhash.length = 32 ∧ m.mask.length = 4 ∧
      m.announced = m.steps.length ∧ m.settings.map List.length = settingSizes m.mask ∧
      ∀ s ∈ m.steps, s.accounts.length ≤ 255 ∧ s.data.length ≤ 65535

theorem every_sound_message_read {m : Message} (formed : m.WellFormed) (sound : m.Sound) :
    read m.parts.flatten = some m := by
  have whole : split m.parts.flatten = some m := by
    cases m with
    | old m =>
      obtain ⟨v, hd, ks, hash, k, ss, ts⟩ := m
      obtain ⟨nk, k32, h32, ek, ns, short, nt, fits, plain⟩ := formed
      simp only at nk k32 h32 ek ns short nt fits plain
      subst ek
      have steps (r : Bytes) := many_write (r := r) fun s hs r => step_write (r := r) (short s hs)
      have tables := many_write (r := []) fun t ht r => table_write (r := r) (fits t ht)
      rw [List.append_nil] at tables
      cases v with
      | true =>
        simp [Message.parts, Old.parts, split, readOld, readHeader, byte, Header.write, List.append_assoc,
          size_write nk, keys_write k32, grab_append h32, size_write ns, steps, size_write nt, tables]
      | false =>
        obtain ⟨rfl, few⟩ := plain rfl
        have steps' := steps []
        rw [List.append_nil] at steps'
        simp [Message.parts, Old.parts, split, readOld, readHeader, byte, Header.write, List.append_assoc,
          size_write nk, keys_write k32, grab_append h32, size_write ns, steps', few]
    | new m =>
      obtain ⟨hd, mask, hash, k, ks, vs, ss⟩ := m
      obtain ⟨k32, h32, m4, ek, sizes, short⟩ := formed
      obtain ⟨_, _, _, _, _, _, few, less, _⟩ := sound
      simp only at k32 h32 m4 ek sizes short few less
      subst ek
      have e1 : (UInt8.ofNat ss.length).toNat = ss.length := by simp [UInt8.toNat_ofNat']; omega
      have e2 : (UInt8.ofNat ks.length).toNat = ks.length := by simp [UInt8.toNat_ofNat']; omega
      have ls (r : Bytes) : many readLengths ss.length ((ss.map fun s => (lengths s).write).flatten ++ r) =
          some (ss.map lengths, r) := by
        have := many_write (read := readLengths) (write := Lengths.write) (xs := ss.map lengths) (r := r)
          fun l _ r => by simp [readLengths, Lengths.write, byte]
        simpa [Function.comp_def] using this
      have bodies := bodies_write (r := []) short
      rw [List.append_nil] at bodies
      simp [Message.parts, New.parts, split, readNew, readHeader, byte, Header.write, List.append_assoc,
        grab_append m4, grab_append h32, e1, e2, keys_write k32, settings_write sizes, ls, bodies]
  simp [read, whole, sound]

end Elva.Transcript
#print axioms Elva.Transcript.every_byte_shown
#print axioms Elva.Transcript.every_byte_once
#print axioms Elva.Transcript.every_step_shown
#print axioms Elva.Transcript.no_two_look_the_same
#print axioms Elva.Transcript.every_account_listed
#print axioms Elva.Transcript.every_sound_message_read
