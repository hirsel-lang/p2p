import Credit
import Lean.Elab.Command

set_option warningAsError true

/-! Conservation of Yamux receive credit, over the arithmetic extracted from
`src/credit.hirsel`. The README beside this file says what is modelled by hand. -/

namespace YamuxCredit
open «hirsel.ai/p2p» «hirsel.ai/p2p».yamux

local notation "W" => (262144 : Nat)
local notation "Q" => (16384 : Nat)
local notation "L" => (49152 : Nat)
local notation "P" => (3145728 : Nat)
local notation "T" => (65536 : Nat)

def held (w : Window) : Nat := w.credit.toNat + w.buffered.toNat + w.consumed.toNat

/-- What a stream's loan takes out of the pool. -/
def backing (w : Window) : Nat := if w.extra.toNat = 0 then 0 else w.extra.toNat + L

/-! ## The extracted arithmetic, exactly -/

theorem sub_some {a b c : UInt64} (h : Hirsel.int.checked_sub a b = some c) :
    c.toNat + b.toNat = a.toNat := by
  unfold Hirsel.int.checked_sub at h
  split at h
  · cases h
    rename_i le
    simp only [Hirsel.Width.toNat, Hirsel.Width.ofNat] at le ⊢
    rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.toNat_lt)]
    omega
  · cases h

theorem sub_none {a b : UInt64} (h : Hirsel.int.checked_sub a b = none) : a.toNat < b.toNat := by
  unfold Hirsel.int.checked_sub at h
  split at h
  · cases h
  · rename_i lt
    simp only [Hirsel.Width.toNat] at lt
    omega

theorem add_ok {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    ∃ c, Hirsel.checkedAdd a b = .ok c ∧ c.toNat = a.toNat + b.toNat := by
  have lt : Hirsel.Width.toNat a + Hirsel.Width.toNat b < Hirsel.Width.size UInt64 := h
  refine ⟨UInt64.ofNat (a.toNat + b.toNat), ?_, UInt64.toNat_ofNat_of_lt' h⟩
  simp only [Hirsel.checkedAdd, Hirsel.int.checked_add, lt, ite_true]
  rfl

theorem add_eq {a b c : UInt64} (h : Hirsel.checkedAdd a b = .ok c) :
    c.toNat = a.toNat + b.toNat := by
  by_cases lt : a.toNat + b.toNat < 2 ^ 64
  · obtain ⟨_, e, sum⟩ := add_ok lt
    cases e.symm.trans h
    exact sum
  · have : ¬ Hirsel.Width.toNat a + Hirsel.Width.toNat b < Hirsel.Width.size UInt64 := lt
    simp only [Hirsel.checkedAdd, Hirsel.int.checked_add, this, ite_false] at h
    cases h

/-- Each law is a predicate on an implementation, so that a broken one can be shown to fail it. -/
def AdmitLaw (f : Window → UInt64 → Option Window) : Prop :=
  ∀ w n, match f w n with
    | some v => v.credit.toNat + n.toNat = w.credit.toNat ∧
        v.buffered = w.buffered ∧ v.consumed = w.consumed ∧ v.extra = w.extra
    | none => w.credit.toNat < n.toNat

def ArriveLaw (f : Window → UInt64 → Except Hirsel.Cause Window) : Prop :=
  ∀ w n, w.buffered.toNat + n.toNat < 2 ^ 64 → ∃ v, f w n = .ok v ∧
    v.credit = w.credit ∧ v.buffered.toNat = w.buffered.toNat + n.toNat ∧ v.consumed = w.consumed ∧
    v.extra = w.extra

def ReadLaw (f : Window → UInt64 → Except Hirsel.Cause (Window × UInt64)) : Prop :=
  ∀ w limit, w.consumed.toNat + w.buffered.toNat < 2 ^ 64 → ∃ v k, f w limit = .ok (v, k) ∧
    k.toNat = min limit.toNat w.buffered.toNat ∧ v.credit = w.credit ∧
    v.buffered.toNat + k.toNat = w.buffered.toNat ∧
    v.consumed.toNat = w.consumed.toNat + k.toNat ∧ v.extra = w.extra

def GrantLaw (f : Window → Except Hirsel.Cause (Option (Window × UInt64))) : Prop :=
  ∀ w, w.credit.toNat + w.consumed.toNat < 2 ^ 64 →
    (w.consumed.toNat < Q → f w = .ok none) ∧
    (Q ≤ w.consumed.toNat → ∃ v, f w = .ok (some (v, w.consumed)) ∧
      v.credit.toNat = w.credit.toNat + w.consumed.toNat ∧ v.buffered = w.buffered ∧
      v.consumed.toNat = 0 ∧ v.extra = w.extra)

/-- A loan reaches the peer only as `consumed` bytes, and the pool pays for it and its blocks. -/
def LendLaw (f : Window → UInt64 → UInt64 → Except Hirsel.Cause (Option (Window × UInt64))) : Prop :=
  ∀ w spare more, more.toNat + L < 2 ^ 64 → w.consumed.toNat + spare.toNat < 2 ^ 64 →
    w.extra.toNat + spare.toNat < 2 ^ 64 → ∃ r, f w spare more = .ok r ∧
    match r with
    | some (v, rest) => v.credit = w.credit ∧ v.buffered = w.buffered ∧
        v.consumed.toNat = w.consumed.toNat + more.toNat ∧
        v.extra.toNat = w.extra.toNat + more.toNat ∧ backing v + rest.toNat = backing w + spare.toNat
    | none => more.toNat = 0 ∨ spare.toNat < more.toNat + L

/-- Only `consumed` bytes pay a loan back. Credit the peer already has is not touched. -/
def WithholdLaw (f : Window → UInt64 → UInt64 → Except Hirsel.Cause (Option (Window × UInt64))) : Prop :=
  ∀ w spare back, backing w + spare.toNat < 2 ^ 64 → ∃ r, f w spare back = .ok r ∧
    match r with
    | some (v, rest) => v.credit = w.credit ∧ v.buffered = w.buffered ∧
        v.consumed.toNat + back.toNat = w.consumed.toNat ∧
        v.extra.toNat + back.toNat = w.extra.toNat ∧ backing v + rest.toNat = backing w + spare.toNat
    | none => back.toNat = 0 ∨ w.consumed.toNat < back.toNat ∨ w.extra.toNat < back.toNat

def ReclaimLaw (f : Window → UInt64 → Except Hirsel.Cause UInt64) : Prop :=
  ∀ w spare, backing w + spare.toNat < 2 ^ 64 →
    ∃ r, f w spare = .ok r ∧ r.toNat = backing w + spare.toNat

def LeftoverLaw (f : Window → UInt64 → Except Hirsel.Cause UInt64) : Prop :=
  ∀ w stored, backing w < 2 ^ 64 → ∃ r, f w stored = .ok r ∧ r.toNat = stored.toNat - backing w

/-- One more stream is let in only while its place fits beside everything counted. -/
def FitsLaw (f : UInt64 → UInt64 → Except Hirsel.Cause Bool) : Prop :=
  ∀ taken places, taken.toNat + (W + Q) < 2 ^ 64 → places.toNat + T < 2 ^ 64 →
    ∃ r, f taken places = .ok r ∧ (r = true ↔ taken.toNat + (W + Q) ≤ places.toNat + T)

def DiscardLaw (f : Window → Window) : Prop :=
  ∀ w, (f w).credit = w.credit ∧ (f w).buffered.toNat = 0 ∧ (f w).consumed = w.consumed ∧
    (f w).extra = w.extra

def SpendLaw (f : UInt64 → UInt64 → UInt64 → UInt64 × UInt64) : Prop :=
  ∀ a q o, q.toNat ≤ Q →
    (f a q o).1.toNat + (f a q o).2.toNat = a.toNat ∧ (f a q o).2.toNat ≤ o.toNat ∧
    q.toNat + (f a q o).2.toNat ≤ Q ∧
    (0 < a.toNat → 0 < o.toNat → q.toNat < Q → 0 < (f a q o).2.toNat)

def WidenLaw (f : UInt64 → UInt64 → UInt64 → Except Hirsel.Cause (Option UInt64)) : Prop :=
  ∀ a q n, a.toNat < 2 ^ 32 → q.toNat ≤ Q → n.toNat < 2 ^ 32 → ∃ r, f a q n = .ok r ∧
    match r with
    | some v => v.toNat = a.toNat + n.toNat ∧ v.toNat + q.toNat < 2 ^ 32
    | none => 2 ^ 32 ≤ a.toNat + q.toNat + n.toNat

theorem admit_law : AdmitLaw admit := by
  intro w n
  unfold admit
  cases h : Hirsel.int.checked_sub w.credit n with
  | some c => exact ⟨sub_some h, rfl, rfl, rfl⟩
  | none => exact sub_none h

theorem arrive_law : ArriveLaw arrive := by
  intro w n h
  obtain ⟨c, hc, sum⟩ := add_ok h
  exact ⟨⟨w.credit, c, w.consumed, w.extra⟩,
    by simp [arrive, hc, bind, Except.bind, pure, Except.pure], rfl, sum, rfl, rfl⟩

theorem read_law : ReadLaw yamux.read := by
  intro w limit h
  unfold yamux.read
  cases e : Hirsel.int.checked_sub w.buffered limit with
  | some rest =>
    have s := sub_some e
    obtain ⟨c, hc, sum⟩ := add_ok (a := w.consumed) (b := limit) (by omega)
    exact ⟨⟨w.credit, rest, c, w.extra⟩, limit, by simp [hc, bind, Except.bind, pure, Except.pure],
      by omega, rfl, s, sum, rfl⟩
  | none =>
    have s := sub_none e
    obtain ⟨c, hc, sum⟩ := add_ok h
    exact ⟨⟨w.credit, 0, c, w.extra⟩, w.buffered, by simp [hc, bind, Except.bind, pure, Except.pure],
      by omega, rfl, by simp, sum, rfl⟩

theorem grant_law : GrantLaw grant := by
  intro w h
  obtain ⟨c, hc, sum⟩ := add_ok h
  have frame : (16384 : UInt64).toNat = 16384 := rfl
  constructor
  · intro few
    have : w.consumed < (16384 : UInt64) := UInt64.lt_iff_toNat_lt.mpr few
    simp [grant, this, pure, Except.pure]
  · intro enough
    have : ¬ w.consumed < (16384 : UInt64) := fun l => by
      have := UInt64.lt_iff_toNat_lt.mp l
      omega
    exact ⟨⟨c, w.buffered, 0, w.extra⟩, by simp [grant, this, hc, bind, Except.bind, pure, Except.pure],
      sum, rfl, by simp, rfl⟩

theorem discard_law : DiscardLaw discard := fun _ => ⟨rfl, rfl, rfl, rfl⟩

theorem eq_zero {a : UInt64} : (a == (0 : UInt64)) = decide (a.toNat = 0) := by
  rw [Bool.eq_iff_iff]
  simp [← UInt64.toNat_inj]

private theorem loan : (49152 : UInt64).toNat = 49152 := rfl

theorem lend_law : LendLaw lend := by
  intro w spare more small consumed_fits extra_fits
  by_cases zero : more.toNat = 0
  · exact ⟨none, by simp [lend, eq_zero, zero, pure, Except.pure], .inl zero⟩
  obtain ⟨cost, hcost, full⟩ : ∃ cost, (if w.extra == (0 : UInt64)
      then Hirsel.checkedAdd more (49152 : UInt64) else .ok more) = .ok cost ∧
      cost.toNat = more.toNat + if w.extra.toNat = 0 then L else 0 := by
    by_cases none_yet : w.extra.toNat = 0
    · obtain ⟨c, hc, sum⟩ := add_ok (a := more) (b := 49152) small
      exact ⟨c, by simp [eq_zero, none_yet, hc], by simp [none_yet, sum, loan]⟩
    · exact ⟨more, by simp [eq_zero, none_yet], by simp [none_yet]⟩
  cases e : Hirsel.int.checked_sub spare cost with
  | none =>
    have s := sub_none e
    refine ⟨none, ?_, .inr (by split at full <;> omega)⟩
    by_cases none_yet : w.extra.toNat = 0 <;>
      simp_all [lend, eq_zero, bind, Except.bind, pure, Except.pure]
  | some rest =>
    have s := sub_some e
    have less : more.toNat ≤ spare.toNat := by split at full <;> omega
    obtain ⟨c, hc, sc⟩ := add_ok (a := w.consumed) (b := more) (by omega)
    obtain ⟨x, hx, sx⟩ := add_ok (a := w.extra) (b := more) (by omega)
    refine ⟨some (⟨w.credit, w.buffered, c, x⟩, rest), ?_, rfl, rfl, sc, sx, ?_⟩
    · by_cases none_yet : w.extra.toNat = 0 <;>
        simp_all [lend, eq_zero, bind, Except.bind, pure, Except.pure]
    · simp only [backing]
      by_cases none_yet : w.extra.toNat = 0 <;> simp only [none_yet, ite_true, ite_false] at full ⊢ <;>
        split <;> omega

theorem withhold_law : WithholdLaw withhold := by
  intro w spare back fits
  by_cases zero : back.toNat = 0
  · exact ⟨none, by simp [withhold, eq_zero, zero, pure, Except.pure], .inl zero⟩
  cases ec : Hirsel.int.checked_sub w.consumed back with
  | none =>
    exact ⟨none, by simp [withhold, eq_zero, zero, ec, pure, Except.pure], .inr (.inl (sub_none ec))⟩
  | some c =>
    cases ex : Hirsel.int.checked_sub w.extra back with
    | none =>
      exact ⟨none, by simp [withhold, eq_zero, zero, ec, ex, pure, Except.pure],
        .inr (.inr (sub_none ex))⟩
    | some x =>
      have sc := sub_some ec
      have sx := sub_some ex
      have lent : w.extra.toNat ≠ 0 := by omega
      simp only [backing, lent, ite_false] at fits
      by_cases done : x.toNat = 0
      · obtain ⟨f, hf, sf⟩ := add_ok (a := back) (b := 49152) (by simp only [loan]; omega)
        rw [loan] at sf
        obtain ⟨r, hr, sr⟩ := add_ok (a := spare) (b := f) (by omega)
        refine ⟨some (⟨w.credit, w.buffered, c, x⟩, r), ?_, rfl, rfl, sc, sx, ?_⟩
        · simp [withhold, eq_zero, zero, ec, ex, done, hf, hr, bind, Except.bind, pure, Except.pure]
        · simp only [backing, done, lent, ite_true, ite_false]
          omega
      · obtain ⟨r, hr, sr⟩ := add_ok (a := spare) (b := back) (by omega)
        refine ⟨some (⟨w.credit, w.buffered, c, x⟩, r), ?_, rfl, rfl, sc, sx, ?_⟩
        · simp [withhold, eq_zero, zero, ec, ex, done, hr, bind, Except.bind, pure, Except.pure]
        · simp only [backing, done, lent, ite_false]
          omega

theorem reclaim_law : ReclaimLaw reclaim := by
  intro w spare fits
  by_cases none_yet : w.extra.toNat = 0
  · exact ⟨spare, by simp [reclaim, eq_zero, none_yet, pure, Except.pure], by simp [backing, none_yet]⟩
  · simp only [backing, none_yet, ite_false] at fits
    obtain ⟨a, ha, sa⟩ := add_ok (a := spare) (b := w.extra) (by omega)
    obtain ⟨r, hr, sr⟩ := add_ok (a := a) (b := 49152) (by simp only [loan]; omega)
    rw [loan] at sr
    exact ⟨r, by simp [reclaim, eq_zero, none_yet, ha, hr, bind, Except.bind],
      by simp only [backing, none_yet, ite_false]; omega⟩

theorem leftover_law : LeftoverLaw leftover := by
  intro w stored fits
  obtain ⟨b, hb, sb⟩ := reclaim_law w 0 (by simpa using fits)
  have sb : b.toNat = backing w := by simpa using sb
  cases e : Hirsel.int.checked_sub stored b with
  | some rest =>
    have := sub_some e
    exact ⟨rest, by simp [leftover, hb, e, bind, Except.bind, pure, Except.pure], by omega⟩
  | none =>
    have := sub_none e
    exact ⟨0, by simp [leftover, hb, e, bind, Except.bind, pure, Except.pure], by simp; omega⟩

theorem fits_law : FitsLaw fits := by
  intro taken places ht hp
  obtain ⟨a, ha, sa⟩ := add_ok (a := taken) (b := 278528) ht
  obtain ⟨b, hb, sb⟩ := add_ok (a := places) (b := 65536) hp
  have one : (278528 : UInt64).toNat = 278528 := rfl
  have two : (65536 : UInt64).toNat = 65536 := rfl
  refine ⟨decide (a ≤ b), by simp [fits, ha, hb, bind, Except.bind, pure, Except.pure], ?_⟩
  rw [decide_eq_true_iff, UInt64.le_iff_toNat_le]
  omega

theorem fits_true {taken places : UInt64} (ok : fits taken places = .ok true) :
    taken.toNat + (W + Q) ≤ places.toNat + T := by
  have one : (278528 : UInt64).toNat = 278528 := rfl
  have two : (65536 : UInt64).toNat = 65536 := rfl
  cases ha : Hirsel.checkedAdd taken 278528 with
  | error => simp [fits, ha, bind, Except.bind] at ok
  | ok a =>
    cases hb : Hirsel.checkedAdd places 65536 with
    | error => simp [fits, ha, hb, bind, Except.bind] at ok
    | ok b =>
      have := add_eq ha
      have := add_eq hb
      have : a ≤ b := by simpa [fits, ha, hb, bind, Except.bind, pure, Except.pure] using ok
      have := UInt64.le_iff_toNat_le.mp this
      omega

theorem fits_from {taken places : Nat} (least : taken + (W + Q) ≤ places + T)
    (small : places + T < 2 ^ 64) : ∃ t p : UInt64, taken ≤ t.toNat ∧ p.toNat = places ∧
      fits t p = .ok true := by
  obtain ⟨t, ht⟩ : ∃ t : UInt64, t.toNat = taken :=
    ⟨_, UInt64.toNat_ofNat_of_lt' (show taken < 2 ^ 64 by omega)⟩
  obtain ⟨p, hp⟩ : ∃ p : UInt64, p.toNat = places :=
    ⟨_, UInt64.toNat_ofNat_of_lt' (show places < 2 ^ 64 by omega)⟩
  obtain ⟨r, ok, law⟩ := fits_law t p (by omega) (by omega)
  cases law.mpr (by omega)
  exact ⟨t, p, Nat.le_of_eq ht.symm, hp, ok⟩

private theorem spend_from {a want o q : UInt64} (fits : want.toNat ≤ o.toNat)
    (room : q.toNat + want.toNat ≤ Q) (live : 0 < o.toNat → q.toNat < Q → 0 < want.toNat) :
    let r := match Hirsel.int.checked_sub a want with
      | some rest => (rest, want)
      | none => ((0 : UInt64), a)
    r.1.toNat + r.2.toNat = a.toNat ∧ r.2.toNat ≤ o.toNat ∧ q.toNat + r.2.toNat ≤ Q ∧
      (0 < a.toNat → 0 < o.toNat → q.toNat < Q → 0 < r.2.toNat) := by
  cases h : Hirsel.int.checked_sub a want with
  | some rest =>
    have := sub_some h
    exact ⟨this, fits, room, fun _ => live⟩
  | none =>
    have := sub_none h
    exact ⟨by simp, by simp only; omega, by simp only; omega, fun p _ _ => p⟩

theorem spend_law : SpendLaw spend := by
  intro a q o hq
  cases h : Hirsel.int.checked_sub (16384 : UInt64) q with
  | none =>
    have := sub_none h
    have : (16384 : UInt64).toNat = 16384 := rfl
    omega
  | some room =>
    have hr := sub_some h
    have : (16384 : UInt64).toNat = 16384 := rfl
    have e : spend a q o = (match Hirsel.int.checked_sub a (if o < room then o else room) with
        | some rest => (rest, if o < room then o else room)
        | none => ((0 : UInt64), a)) := by
      unfold spend
      simp only [h]
      cases Hirsel.int.checked_sub a (if o < room then o else room) <;> rfl
    rw [e]
    by_cases lt : o < room
    · have l := UInt64.lt_iff_toNat_lt.mp lt
      simp only [lt, ite_true]
      exact spend_from (Nat.le_refl _) (by omega) (fun p _ => p)
    · have l : ¬ o.toNat < room.toNat := fun x => lt (UInt64.lt_iff_toNat_lt.mpr x)
      simp only [lt, ite_false]
      exact spend_from (by omega) (by omega) (fun _ p => by omega)

theorem widen_law : WidenLaw widen := by
  intro a q n ha hq hn
  obtain ⟨x, hx, sx⟩ := add_ok (a := n) (b := a) (by omega)
  obtain ⟨y, hy, sy⟩ := add_ok (a := x) (b := q) (by omega)
  obtain ⟨z, hz, sz⟩ := add_ok (a := a) (b := n) (by omega)
  have top : (4294967295 : UInt64).toNat = 4294967295 := rfl
  by_cases big : y > (4294967295 : UInt64)
  · have := UInt64.lt_iff_toNat_lt.mp big
    exact ⟨none, by simp [widen, hx, hy, big, bind, Except.bind, pure, Except.pure], by omega⟩
  · have : ¬ (4294967295 : UInt64).toNat < y.toNat := fun l => big (UInt64.lt_iff_toNat_lt.mpr l)
    exact ⟨some z, by simp [widen, hx, hy, hz, big, bind, Except.bind, pure, Except.pure],
      by omega, by omega⟩

/-! ## One connection as a receiver

`spare` is the storage for loans that no stream has. `left` body bytes are still to arrive for the stream `receiving`. `lost` is what a reset dropped
unread. It exists only here: the code forgets those bytes and never returns their credit. `ended` is
the peer's FIN and `shut` ours. -/

structure Stream where
  id : Nat
  window : Window
  lost : Nat
  live : Bool
  ended : Bool
  shut : Bool

/-- A stream that will never send or receive again. It keeps its row until the caller lets go. -/
def over (s : Stream) : Bool := !s.live || (s.ended && s.shut)

/-- What a stream takes of the storage of all places. -/
def weight (s : Stream) : Nat :=
  if over s = true then s.window.buffered.toNat - backing s.window else W + Q

def weigh (l : List Stream) : Nat := (l.map weight).sum

/-- `side` is the parity of locally opened IDs and `next` the next of them. `used` holds the IDs the
peer has opened, in any order, and 0, which names the session. -/
structure Conn where
  streams : List Stream
  spare : UInt64
  left : UInt64
  receiving : Nat
  side : Nat
  next : Nat
  used : List Nat

def set (streams : List Stream) (id : Nat) (f : Stream → Stream) : List Stream :=
  streams.map fun s => if s.id = id then f s else s

def fresh (id : Nat) : Stream := ⟨id, whole, 0, true, false, false⟩

/-- When a stream may open. The code also counts what many small chunks of ended streams
take beside their bytes, so its `taken` can be more than `weigh`. -/
def Room (slots : Nat) (c : Conn) : Prop :=
  c.streams.length < 2 * slots ∧ ∃ taken places : UInt64, weigh c.streams ≤ taken.toNat ∧
    places.toNat = slots * (W + Q) ∧ fits taken places = .ok true

/-- Every change `receive.hirsel` and `yamux.hirsel` make to a receive budget. `slots` is the
number of streams `new` funded, and `pool` what it set aside for loans. -/
inductive Step (slots : Nat) (pool : UInt64) : Conn → Conn → Prop
  | openLocal {c} : Room slots c →
      Step slots pool c { c with streams := c.streams ++ [fresh c.next], next := c.next + 2 }
  | openRemote {c id} : c.left.toNat = 0 → id % 2 ≠ c.side → id ∉ c.used → Room slots c →
      Step slots pool c { c with streams := c.streams ++ [fresh id], used := id :: c.used }
  | refuseRemote {c id} : c.left.toNat = 0 → id % 2 ≠ c.side → id ∉ c.used →
      Step slots pool c { c with used := id :: c.used }
  | drainHeader {c n} : c.left.toNat = 0 → n.toNat ≤ W + pool.toNat →
      Step slots pool c { c with left := n, receiving := 0 }
  | header {c s n v} : c.left.toNat = 0 → s ∈ c.streams → s.live = true → s.ended = false →
      admit s.window n = some v →
      Step slots pool c { c with
        streams := set c.streams s.id ({ · with window := v }), left := n, receiving := s.id }
  | body {c s} {k rest : UInt64} {v} : s ∈ c.streams → s.id = c.receiving →
      rest.toNat + k.toNat = c.left.toNat → arrive s.window k = .ok v →
      Step slots pool c { c with streams := set c.streams s.id ({ · with window := v }), left := rest }
  | drainBody {c} {k rest : UInt64} : (∀ s ∈ c.streams, s.id ≠ c.receiving) →
      rest.toNat + k.toNat = c.left.toNat → Step slots pool c { c with left := rest }
  | recv {c s limit v k} : s ∈ c.streams → s.live = true → yamux.read s.window limit = .ok (v, k) →
      Step slots pool c { c with streams := set c.streams s.id ({ · with window := v }) }
  | update {c s v} {d : UInt64} : s ∈ c.streams → s.live = true → s.ended = false →
      grant s.window = .ok (some (v, d)) →
      Step slots pool c { c with streams := set c.streams s.id ({ · with window := v }) }
  | finish {c s} : c.left.toNat = 0 → s ∈ c.streams →
      Step slots pool c { c with streams := set c.streams s.id ({ · with ended := true }) }
  | shut {c s} : s ∈ c.streams →
      Step slots pool c { c with streams := set c.streams s.id ({ · with shut := true }) }
  | reset {c s} : c.left.toNat = 0 → s ∈ c.streams → s.live = true →
      Step slots pool c { c with streams := set c.streams s.id fun s =>
        { s with
          window := discard s.window, lost := s.lost + s.window.buffered.toNat, live := false } }
  | lend {c s v} {more rest : UInt64} : s ∈ c.streams → s.live = true → s.ended = false →
      more.toNat ≤ pool.toNat → lend s.window c.spare more = .ok (some (v, rest)) →
      Step slots pool c { c with
        streams := set c.streams s.id ({ · with window := v }), spare := rest }
  | withhold {c s v} {back rest : UInt64} : s ∈ c.streams → s.live = true → s.ended = false →
      withhold s.window c.spare back = .ok (some (v, rest)) →
      Step slots pool c { c with
        streams := set c.streams s.id ({ · with window := v }), spare := rest }
  | remove {c s rest} : s ∈ c.streams → reclaim s.window c.spare = .ok rest →
      Step slots pool c { c with streams := c.streams.filter (·.id ≠ s.id), spare := rest }

/-- `new` sets aside at most 3 MiB. -/
inductive Reachable (slots : Nat) (pool : UInt64) : Conn → Prop
  | client : pool.toNat ≤ P → Reachable slots pool ⟨[], pool, 0, 0, 1, 1, [0]⟩
  | server : pool.toNat ≤ P → Reachable slots pool ⟨[], pool, 0, 0, 0, 2, [0]⟩
  | step {c d} : Reachable slots pool c → Step slots pool c d → Reachable slots pool d

def arriving (c : Conn) (id : Nat) : Nat := if id = c.receiving then c.left.toNat else 0

/-- Credit the peer holds, body still arriving, unread, waiting to be returned, lost to a reset. -/
def total (c : Conn) (s : Stream) : Nat := held s.window + arriving c s.id + s.lost

def Issued (c : Conn) (id : Nat) : Prop := if id % 2 = c.side then id < c.next else id ∈ c.used

/-- Storage behind every loan. -/
def lent (l : List Stream) : Nat := (l.map (backing ·.window)).sum

structure Inv (slots : Nat) (pool : UInt64) (c : Conn) : Prop where
  funded : ∀ s ∈ c.streams, total c s = W + s.window.extra.toNat
  paid : lent c.streams + c.spare.toNat = pool.toNat
  small : pool.toNat ≤ P
  dropped : ∀ s ∈ c.streams, s.live = true → s.lost = 0
  unique : (c.streams.map (·.id)).Nodup
  issued : ∀ s ∈ c.streams, Issued c s.id
  real : ∀ s ∈ c.streams, s.id ≠ 0
  known : Issued c c.receiving
  parity : c.next % 2 = c.side
  some_next : 0 < c.next
  session : 0 ∈ c.used
  admitted : c.streams.length ≤ 2 * slots
  places : weigh c.streams ≤ slots * (W + Q) + T
  quiet : ∀ s ∈ c.streams, s.live = false ∨ s.ended = true → arriving c s.id = 0

theorem mem_set {l : List Stream} {id : Nat} {f : Stream → Stream} {t : Stream}
    (h : t ∈ set l id f) : (∃ s ∈ l, s.id = id ∧ t = f s) ∨ (t ∈ l ∧ t.id ≠ id) := by
  obtain ⟨s, hs, e⟩ := List.mem_map.mp h
  by_cases same : s.id = id
  · simp only [same, ite_true] at e
    exact .inl ⟨s, hs, same, e.symm⟩
  · simp only [same, ite_false] at e
    exact .inr (e ▸ ⟨hs, same⟩)

theorem set_ids {l : List Stream} {id : Nat} {f : Stream → Stream} (keep : ∀ s, (f s).id = s.id) :
    (set l id f).map (·.id) = l.map (·.id) := by
  simp only [set, List.map_map]
  apply List.map_congr_left
  intro s _
  simp only [Function.comp]
  split
  · exact keep s
  · rfl

theorem same_stream {l : List Stream} (h : (l.map (·.id)).Nodup) {s t : Stream}
    (hs : s ∈ l) (ht : t ∈ l) (e : s.id = t.id) : s = t := by
  induction l with
  | nil => cases hs
  | cons x r ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hs with a | a <;> rcases List.mem_cons.mp ht with b | b
    · exact a.trans b.symm
    · exact absurd (a ▸ e ▸ List.mem_map_of_mem (f := (·.id)) b) h.1
    · exact absurd (b ▸ e ▸ List.mem_map_of_mem (f := (·.id)) a) h.1
    · exact ih h.2 a b

theorem backed {l : List Stream} {s : Stream} (hs : s ∈ l) : backing s.window ≤ lent l := by
  induction l with
  | nil => cases hs
  | cons x r ih =>
    simp only [lent, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.mp hs with e | hs
    · subst e
      omega
    · have := ih hs
      omega

theorem set_absent {l : List Stream} {id : Nat} {f : Stream → Stream}
    (h : ∀ s ∈ l, s.id ≠ id) : set l id f = l := by
  induction l with
  | nil => rfl
  | cons x r ih =>
    have := h x (List.mem_cons_self ..)
    have := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    simp_all [set]

theorem sum_set (g : Stream → Nat) {l : List Stream} (unique : (l.map (·.id)).Nodup) {s : Stream} (hs : s ∈ l)
    {f : Stream → Stream} :
    ((set l s.id f).map g).sum + g s = (l.map g).sum + g (f s) := by
  induction l with
  | nil => cases hs
  | cons x r ih =>
    simp only [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp hs with e | hs
    · subst e
      have := set_absent (l := r) (id := s.id) (f := f) fun t ht e =>
        unique.1 (e ▸ List.mem_map_of_mem (f := (·.id)) ht)
      simp only [set, List.map_cons, List.sum_cons, ite_true] at this ⊢
      rw [this]
      omega
    · have ne : x.id ≠ s.id := fun e => unique.1 (e ▸ List.mem_map_of_mem (f := (·.id)) hs)
      have := ih unique.2 hs
      simp only [set, List.map_cons, List.sum_cons, ne, ite_false] at this ⊢
      omega

theorem sum_filter (g : Stream → Nat) {l : List Stream} (unique : (l.map (·.id)).Nodup) {s : Stream} (hs : s ∈ l) :
    ((l.filter (·.id ≠ s.id)).map g).sum + g s = (l.map g).sum := by
  induction l with
  | nil => cases hs
  | cons x r ih =>
    simp only [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp hs with e | hs
    · subst e
      have : r.filter (·.id ≠ s.id) = r := List.filter_eq_self.mpr fun t ht => by
        simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
        exact fun e => unique.1 (e ▸ List.mem_map_of_mem (f := (·.id)) ht)
      simp only [List.filter_cons, ne_eq, not_true, decide_false, Bool.false_eq_true, ite_false] at this ⊢
      rw [this]
      simp only [List.map_cons, List.sum_cons]
      omega
    · have ne : x.id ≠ s.id := fun e => unique.1 (e ▸ List.mem_map_of_mem (f := (·.id)) hs)
      have := ih unique.2 hs
      simp only [List.filter_cons, ne_eq, ne, not_false_eq_true, decide_true, ite_true] at this ⊢
      simp only [List.map_cons, List.sum_cons] at this ⊢
      omega

/-- A change to one stream, its loan and the arriving body keeps the invariant when that stream
still adds up, the pool does too, and no other stream had body arriving before or after. -/
theorem change {slots : Nat} {pool : UInt64} {c : Conn} (inv : Inv slots pool c) {s : Stream} (hs : s ∈ c.streams)
    {f : Stream → Stream} (keep : ∀ t, (f t).id = t.id) {spare left : UInt64} {receiving : Nat}
    (adds : held (f s).window + (if s.id = receiving then left.toNat else 0) + (f s).lost =
      W + (f s).window.extra.toNat)
    (pays : backing (f s).window + spare.toNat = backing s.window + c.spare.toNat)
    (others : ∀ id, id ≠ s.id → (if id = receiving then left.toNat else 0) = arriving c id)
    (known : Issued c receiving) (dropped : (f s).live = true → (f s).lost = 0)
    (lighter : weight (f s) ≤ weight s)
    (quiet : (f s).live = false ∨ (f s).ended = true →
      (if s.id = receiving then left.toNat else 0) = 0) :
    Inv slots pool { c with streams := set c.streams s.id f, spare, left, receiving } where
  funded t ht := by
    rcases mem_set ht with ⟨u, hu, e, rfl⟩ | ⟨old, ne⟩
    · cases same_stream inv.unique hu hs e
      simp only [total, arriving, keep]
      exact adds
    · have := inv.funded t old
      simp only [total, arriving] at this ⊢
      rw [others t.id ne]
      exact this
  paid := by
    have := sum_set (backing ·.window) inv.unique hs (f := f)
    have := inv.paid
    simp only [lent] at this
    show ((set c.streams s.id f).map (backing ·.window)).sum + spare.toNat = pool.toNat
    omega
  small := inv.small
  dropped t ht := by
    rcases mem_set ht with ⟨u, hu, e, rfl⟩ | ⟨old, _⟩
    · cases same_stream inv.unique hu hs e
      exact dropped
    · exact inv.dropped t old
  unique := by
    show ((set c.streams s.id f).map (·.id)).Nodup
    rw [set_ids keep]
    exact inv.unique
  issued t ht := by
    rcases mem_set ht with ⟨u, hu, _, rfl⟩ | ⟨old, _⟩
    · rw [keep]
      exact inv.issued u hu
    · exact inv.issued t old
  real t ht := by
    rcases mem_set ht with ⟨u, hu, _, rfl⟩ | ⟨old, _⟩
    · rw [keep]
      exact inv.real u hu
    · exact inv.real t old
  known := known
  parity := inv.parity
  some_next := inv.some_next
  session := inv.session
  admitted := by
    show (set c.streams s.id f).length ≤ 2 * slots
    simpa [set] using inv.admitted
  places := by
    have := sum_set weight inv.unique hs (f := f)
    have := inv.places
    simp only [weigh] at this
    show ((set c.streams s.id f).map weight).sum ≤ slots * (W + Q) + T
    omega
  quiet t ht done := by
    rcases mem_set ht with ⟨u, hu, e, rfl⟩ | ⟨old, ne⟩
    · cases same_stream inv.unique hu hs e
      simp only [arriving, keep]
      exact quiet done
    · have := inv.quiet t old done
      show (if t.id = receiving then left.toNat else 0) = 0
      rw [others t.id ne]
      exact this

theorem issued_later {c : Conn} {next i : Nat} {used : List Nat}
    (grows : c.next ≤ next ∧ c.used ⊆ used) (h : Issued c i) : Issued { c with next, used } i := by
  unfold Issued at h ⊢
  by_cases p : i % 2 = c.side <;> simp only [p, ite_true, ite_false] at h ⊢
  · omega
  · exact grows.2 h

/-- A new stream starts with a whole window and an ID no stream or body has used. -/
theorem opened {slots : Nat} {pool : UInt64} {c : Conn} (inv : Inv slots pool c) {id next : Nat}
    {used : List Nat} (new : ¬ Issued c id) (grows : c.next ≤ next ∧ c.used ⊆ used) (parity : next % 2 = c.side)
    (now : if id % 2 = c.side then id < next else id ∈ used) (room : Room slots c)
    (real : id ≠ 0) :
    Inv slots pool { c with streams := c.streams ++ [fresh id], next, used } := by
  have older : ∀ i, Issued c i → Issued { c with next, used } i := fun _ => issued_later grows
  refine ⟨?_, ?_, inv.small, ?_, ?_, ?_, ?_, older _ inv.known, parity,
    Nat.lt_of_lt_of_le inv.some_next grows.1, grows.2 inv.session,
    by simpa using Nat.succ_le_of_lt room.1, ?_, ?_⟩
  · intro s hs
    rcases List.mem_append.mp hs with old | hs
    · exact inv.funded s old
    · cases List.mem_singleton.mp hs
      have : id ≠ c.receiving := fun e => new (e ▸ inv.known)
      simp only [total, arriving, fresh, this, ite_false]
      rfl
  · have := inv.paid
    simpa [lent, fresh, whole, backing] using this
  · intro s hs live
    rcases List.mem_append.mp hs with old | hs
    · exact inv.dropped s old live
    · cases List.mem_singleton.mp hs
      rfl
  · simp only [List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.mpr ⟨inv.unique, by simp, ?_⟩
    intro a ha b hb e
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
    have same : s.id = id := e.trans (List.mem_singleton.mp hb)
    exact new (same ▸ inv.issued s hs)
  · intro s hs
    rcases List.mem_append.mp hs with old | hs
    · exact older _ (inv.issued s old)
    · cases List.mem_singleton.mp hs
      exact now
  · intro s hs
    rcases List.mem_append.mp hs with old | hs
    · exact inv.real s old
    · cases List.mem_singleton.mp hs
      exact real
  · obtain ⟨_, taken, places, counted, all, ok⟩ := room
    have := fits_true ok
    simp only [weigh] at counted
    simp only [weigh, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    have : weight (fresh id) = W + Q := rfl
    omega
  · intro s hs done
    rcases List.mem_append.mp hs with old | hs
    · exact inv.quiet s old done
    · cases List.mem_singleton.mp hs
      simp [fresh] at done

/-- Ending a stream gives up its place: its unread bytes beside its loan are at most a window. -/
theorem weight_ends {slots : Nat} {pool : UInt64} {c : Conn} (inv : Inv slots pool c) {s t : Stream}
    (hs : s ∈ c.streams) (same : t.window = s.window) (still : over s = true → over t = true) :
    weight t ≤ weight s := by
  have p := inv.funded s hs
  simp only [total, held] at p
  have : s.window.extra.toNat ≤ backing s.window := by simp only [backing]; split <;> omega
  simp only [weight, same]
  by_cases a : over s = true
  · simp [a, still a]
  · by_cases b : over t = true <;> simp only [a, b, ite_true, ite_false, Bool.false_eq_true] <;> omega

theorem weight_open {s : Stream} (live : s.live = true) (open_ : s.ended = false) :
    weight s = W + Q := by simp [weight, over, live, open_]

theorem weight_reads {s t : Stream} (flags : over t = over s) (extra : t.window.extra = s.window.extra)
    (less : t.window.buffered.toNat ≤ s.window.buffered.toNat) : weight t ≤ weight s := by
  simp only [weight, flags, backing, extra]
  split <;> omega

theorem parts {slots : Nat} {pool : UInt64} {c : Conn} (inv : Inv slots pool c) {s : Stream} (hs : s ∈ c.streams) :
    s.window.credit.toNat + s.window.buffered.toNat + s.window.consumed.toNat +
      arriving c s.id + s.lost = W + s.window.extra.toNat := inv.funded s hs

/-- A loan is never longer than the pool, so nothing here comes near 64 bits. -/
theorem bounded {slots : Nat} {pool : UInt64} {c : Conn} (inv : Inv slots pool c) {s : Stream}
    (hs : s ∈ c.streams) : s.window.extra.toNat ≤ P ∧ c.spare.toNat ≤ P ∧
      backing s.window + c.spare.toNat ≤ P := by
  have b := backed hs
  have := inv.paid
  have := inv.small
  have : s.window.extra.toNat ≤ backing s.window := by simp only [backing]; split <;> omega
  omega

theorem arrive_eq {w v : Window} {n : UInt64} (ok : arrive w n = .ok v)
    (fits : w.buffered.toNat + n.toNat < 2 ^ 64) :
    v.credit = w.credit ∧ v.buffered.toNat = w.buffered.toNat + n.toNat ∧
      v.consumed = w.consumed ∧ v.extra = w.extra := by
  obtain ⟨_, e, h⟩ := arrive_law w n fits
  cases e.symm.trans ok
  exact h

theorem read_eq {w v : Window} {limit k : UInt64} (ok : yamux.read w limit = .ok (v, k))
    (fits : w.consumed.toNat + w.buffered.toNat < 2 ^ 64) :
    k.toNat = min limit.toNat w.buffered.toNat ∧ v.credit = w.credit ∧
      v.buffered.toNat + k.toNat = w.buffered.toNat ∧
      v.consumed.toNat = w.consumed.toNat + k.toNat ∧ v.extra = w.extra := by
  obtain ⟨_, _, e, h⟩ := read_law w limit fits
  cases e.symm.trans ok
  exact h

theorem grant_eq {w v : Window} {d : UInt64} (ok : grant w = .ok (some (v, d)))
    (fits : w.credit.toNat + w.consumed.toNat < 2 ^ 64) :
    d = w.consumed ∧ Q ≤ w.consumed.toNat ∧ v.credit.toNat = w.credit.toNat + w.consumed.toNat ∧
      v.buffered = w.buffered ∧ v.consumed.toNat = 0 ∧ v.extra = w.extra := by
  obtain ⟨few, enough⟩ := grant_law w fits
  by_cases q : w.consumed.toNat < Q
  · cases (few q).symm.trans ok
  · obtain ⟨_, e, h⟩ := enough (by omega)
    cases e.symm.trans ok
    exact ⟨rfl, by omega, h⟩

theorem lend_eq {w v : Window} {spare more rest : UInt64}
    (ok : lend w spare more = .ok (some (v, rest))) (small : more.toNat ≤ P)
    (consumed_fits : w.consumed.toNat + spare.toNat < 2 ^ 64)
    (extra_fits : w.extra.toNat + spare.toNat < 2 ^ 64) :
    v.credit = w.credit ∧ v.buffered = w.buffered ∧
      v.consumed.toNat = w.consumed.toNat + more.toNat ∧
      v.extra.toNat = w.extra.toNat + more.toNat ∧
      backing v + rest.toNat = backing w + spare.toNat := by
  obtain ⟨_, e, h⟩ := lend_law w spare more (by omega) consumed_fits extra_fits
  cases e.symm.trans ok
  exact h

theorem withhold_eq {w v : Window} {spare back rest : UInt64}
    (ok : withhold w spare back = .ok (some (v, rest)))
    (fits : backing w + spare.toNat < 2 ^ 64) :
    v.credit = w.credit ∧ v.buffered = w.buffered ∧
      v.consumed.toNat + back.toNat = w.consumed.toNat ∧
      v.extra.toNat + back.toNat = w.extra.toNat ∧
      backing v + rest.toNat = backing w + spare.toNat := by
  obtain ⟨_, e, h⟩ := withhold_law w spare back fits
  cases e.symm.trans ok
  exact h

theorem step_keeps {slots : Nat} {pool : UInt64} {c d : Conn} (inv : Inv slots pool c) (h : Step slots pool c d) :
    Inv slots pool d := by
  have idle : c.left.toNat = 0 → ∀ id, arriving c id = 0 := by
    intro z id
    unfold arriving
    split <;> omega
  cases h with
  | openLocal room =>
    have p := inv.parity
    refine opened inv ?_ ⟨by omega, fun _ h => h⟩ (by omega) ?_ room
      (Nat.ne_of_gt inv.some_next)
    · simp [Issued, p]
    · simp [p]
  | openRemote _ side unused room =>
    refine opened inv ?_ ⟨Nat.le_refl _, List.subset_cons_self _ _⟩ inv.parity ?_ room
      (fun e => unused (e ▸ inv.session))
    · simpa only [Issued, side, ite_false] using unused
    · simp [side]
  | @refuseRemote id _ _ _ =>
    have grows := And.intro (Nat.le_refl c.next) (List.subset_cons_self id c.used)
    exact ⟨inv.funded, inv.paid, inv.small, inv.dropped, inv.unique, fun s hs => issued_later grows (inv.issued s hs), inv.real,
      issued_later grows inv.known,
      inv.parity, inv.some_next, grows.2 inv.session, inv.admitted, inv.places, inv.quiet⟩
  | drainHeader z small =>
    have zero : Issued c 0 := by
      unfold Issued
      split
      · exact inv.some_next
      · exact inv.session
    refine ⟨?_, inv.paid, inv.small, inv.dropped, inv.unique, inv.issued, inv.real, zero, inv.parity,
      inv.some_next, inv.session, inv.admitted, inv.places,
      fun s hs _ => by simp [arriving, inv.real s hs]⟩
    intro s hs
    have := inv.funded s hs
    rw [total, idle z] at this
    simpa [total, arriving, inv.real s hs] using this
  | @header s n v z hs live open_ ok =>
    have law := admit_law s.window n
    rw [ok] at law
    have p := parts inv hs
    rw [idle z] at p
    refine change inv hs (by intro _; rfl) ?_ ?_ ?_ (inv.issued _ hs)
      (by simpa using inv.dropped _ hs)
      (by rw [weight_open live open_]; exact Nat.le_of_eq (weight_open live open_))
      (by simp [live, open_])
    · simp only [held, ite_true, law.2.1, law.2.2.1, law.2.2.2]
      omega
    · simp only [backing, law.2.2.2]
    · intro id ne
      simp [ne, idle z]
  | body hs same split ok =>
    have p := parts inv hs
    have b := bounded inv hs
    simp only [arriving, same, ite_true] at p
    obtain ⟨h1, h2, h3, h4⟩ := arrive_eq ok (by omega)
    refine change inv hs (by intro _; rfl) ?_ ?_ ?_ inv.known (by simpa using inv.dropped _ hs)
      ?_ ?_
    · simp only [held, same, ite_true, h1, h3, h4]
      omega
    · simp only [backing, h4]
    · intro id ne
      simp [arriving, same ▸ ne]
    · rename_i s k rest v
      by_cases done : over s = true
      · have : c.left.toNat = 0 := by
          have := inv.quiet s hs (by simp only [over, Bool.or_eq_true, Bool.and_eq_true,
            Bool.not_eq_true'] at done; exact done.imp id And.left)
          simpa [arriving, same] using this
        exact weight_reads rfl h4 (by simp only [h2]; omega)
      · have : over { s with window := v } = over s := rfl
        simp [weight, this, done]
    · intro done
      have := inv.quiet _ hs done
      simp only [arriving, same, ite_true] at this ⊢
      omega
  | drainBody none split =>
    refine ⟨?_, inv.paid, inv.small, inv.dropped, inv.unique, inv.issued, inv.real, inv.known,
      inv.parity, inv.some_next, inv.session, inv.admitted, inv.places,
      fun s hs _ => by simp [arriving, none s hs]⟩
    intro s hs
    have := inv.funded s hs
    simpa [total, arriving, none s hs] using this
  | recv hs live ok =>
    have p := parts inv hs
    have b := bounded inv hs
    obtain ⟨_, h1, h2, h3, h4⟩ := read_eq ok (by omega)
    refine change inv hs (by intro _; rfl) ?_ (by simp only [backing, h4]) (fun _ _ => rfl) inv.known
      (by simpa using inv.dropped _ hs) (weight_reads rfl h4 (by simp only; omega)) (fun h => (inv.quiet _ hs :) h)
    simp only [held, h1, h4]
    simp only [arriving] at p
    omega
  | update hs live open_ ok =>
    have p := parts inv hs
    have b := bounded inv hs
    obtain ⟨_, _, h1, h2, h3, h4⟩ := grant_eq ok (by omega)
    refine change inv hs (by intro _; rfl) ?_ (by simp only [backing, h4]) (fun _ _ => rfl) inv.known
      (by simpa using inv.dropped _ hs)
      (by rw [weight_open live open_]; exact Nat.le_of_eq (weight_open live open_)) (fun h => (inv.quiet _ hs :) h)
    simp only [held, h2, h4]
    simp only [arriving] at p
    omega
  | finish z hs =>
    have p := parts inv hs
    refine change inv hs (by intro _; rfl) ?_ rfl (fun _ _ => rfl) inv.known
      (by simpa using inv.dropped _ hs)
      (weight_ends inv hs rfl (by simp only [over]; intro h; revert h; simp; grind))
      (fun _ => idle z _)
    simp only [held]
    simp only [arriving] at p
    omega
  | shut hs =>
    have p := parts inv hs
    refine change inv hs (by intro _; rfl) ?_ rfl (fun _ _ => rfl) inv.known
      (by simpa using inv.dropped _ hs)
      (weight_ends inv hs rfl (by simp only [over]; intro h; revert h; simp; grind))
      (fun h => (inv.quiet _ hs :) h)
    simp only [held]
    simp only [arriving] at p
    omega
  | reset z hs live =>
    have p := parts inv hs
    have law := discard_law
    refine change inv hs (by intro _; rfl) ?_ (by simp only [backing, law _]) (fun _ _ => rfl) inv.known
      (by simp) (by simp [weight, over, law _]) (fun _ => idle z _)
    simp only [held, law _]
    simp only [arriving] at p
    omega
  | lend hs live open_ small ok =>
    have p := parts inv hs
    have b := bounded inv hs
    have := inv.small
    obtain ⟨h1, h2, h3, h4, h5⟩ := lend_eq ok (by omega) (by omega) (by omega)
    refine change inv hs (by intro _; rfl) ?_ h5 (fun _ _ => rfl) inv.known
      (by simpa using inv.dropped _ hs)
      (by rw [weight_open live open_]; exact Nat.le_of_eq (weight_open live open_)) (fun h => (inv.quiet _ hs :) h)
    simp only [held, h1, h2]
    simp only [arriving] at p
    omega
  | withhold hs live open_ ok =>
    have p := parts inv hs
    have b := bounded inv hs
    obtain ⟨h1, h2, h3, h4, h5⟩ := withhold_eq ok (by omega)
    refine change inv hs (by intro _; rfl) ?_ h5 (fun _ _ => rfl) inv.known
      (by simpa using inv.dropped _ hs)
      (by rw [weight_open live open_]; exact Nat.le_of_eq (weight_open live open_)) (fun h => (inv.quiet _ hs :) h)
    simp only [held, h1, h2]
    simp only [arriving] at p
    omega
  | @remove s rest hs ok =>
    have b := bounded inv hs
    have paid : lent (c.streams.filter (·.id ≠ s.id)) + rest.toNat = pool.toNat := by
      obtain ⟨_, e, back⟩ := reclaim_law s.window c.spare (by omega)
      cases e.symm.trans ok
      have := sum_filter (backing ·.window) inv.unique hs
      have := inv.paid
      simp only [lent] at this ⊢
      omega
    have lighter : weigh (c.streams.filter (·.id ≠ s.id)) ≤ weigh c.streams := by
      have := sum_filter weight inv.unique hs
      simp only [weigh] at this ⊢
      omega
    refine ⟨fun s hs => inv.funded s (List.mem_filter.mp hs).1, paid, inv.small,
      fun s hs => inv.dropped s (List.mem_filter.mp hs).1,
      inv.unique.sublist ((List.filter_sublist).map _),
      fun s hs => inv.issued s (List.mem_filter.mp hs).1,
      fun s hs => inv.real s (List.mem_filter.mp hs).1, inv.known, inv.parity, inv.some_next, inv.session,
      Nat.le_trans (List.length_filter_le _ _) inv.admitted, Nat.le_trans lighter inv.places,
      fun s hs => inv.quiet s (List.mem_filter.mp hs).1⟩

theorem reachable_inv {slots : Nat} {pool : UInt64} {c : Conn} (h : Reachable slots pool c) : Inv slots pool c := by
  induction h with
  | client small => exact ⟨by simp, by simp [lent], small, by simp, by simp, by simp, by simp, by simp [Issued], rfl, by simp, by simp, by simp, by simp [weigh], by simp⟩
  | server small => exact ⟨by simp, by simp [lent], small, by simp, by simp, by simp, by simp, by simp [Issued], by simp, by simp, by simp, by simp, by simp [weigh], by simp⟩
  | step _ s ih => exact step_keeps ih s

/-! ## What follows for every reachable connection -/

/-- What a stream can come to hold. -/
def storage (c : Conn) (s : Stream) : Nat :=
  if over s = true then s.window.buffered.toNat else total c s + Q

section reached
variable {slots : Nat} {pool : UInt64} {c : Conn} (reached : Reachable slots pool c)
include reached

/-- Nothing is lost, duplicated or issued twice. Every term is a natural number, and
`arithmetic_never_faults` rules out wrapping in the code. -/
theorem conserved {s : Stream} (hs : s ∈ c.streams) :
    s.window.credit.toNat + arriving c s.id + s.window.buffered.toNat +
      s.window.consumed.toNat + s.lost = W + s.window.extra.toNat := by
  have := parts (reachable_inv reached) hs
  omega

/-- The code's additions cannot overflow, an update fits its 32-bit field, and arriving bytes
fit the window and the loan beside unread ones. -/
theorem arithmetic_never_faults {s : Stream} (hs : s ∈ c.streams) :
    (∀ k : UInt64, s.id = c.receiving → k.toNat ≤ c.left.toNat →
      ∃ v, arrive s.window k = .ok v ∧ v.buffered.toNat ≤ W + s.window.extra.toNat) ∧
    (∀ limit, ∃ r, yamux.read s.window limit = .ok r) ∧
    (∃ r, grant s.window = .ok r ∧ ∀ v d, r = some (v, d) →
      v.credit.toNat ≤ W + s.window.extra.toNat ∧ d.toNat < 2 ^ 32) ∧
    (∀ more : UInt64, more.toNat ≤ pool.toNat → ∃ r, lend s.window c.spare more = .ok r) ∧
    (∀ back, ∃ r, withhold s.window c.spare back = .ok r) ∧
    ∃ r, reclaim s.window c.spare = .ok r := by
  have p := conserved reached hs
  have b := bounded (reachable_inv reached) hs
  have small := (reachable_inv reached).small
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k e small
    simp only [arriving, e, ite_true] at p
    obtain ⟨v, ok, _, sum, _⟩ := arrive_law s.window k (by omega)
    exact ⟨v, ok, by omega⟩
  · intro limit
    obtain ⟨v, k, ok, _⟩ := read_law s.window limit (by omega)
    exact ⟨_, ok⟩
  · obtain ⟨few, enough⟩ := grant_law s.window (by omega)
    by_cases q : s.window.consumed.toNat < Q
    · exact ⟨_, few q, by simp⟩
    · obtain ⟨v, ok, sum, _⟩ := enough (by omega)
      refine ⟨_, ok, ?_⟩
      rintro _ _ ⟨⟩
      exact ⟨by omega, by omega⟩
  · intro more few
    obtain ⟨r, ok, _⟩ := lend_law s.window c.spare more (by omega) (by omega) (by omega)
    exact ⟨r, ok⟩
  · intro back
    obtain ⟨r, ok, _⟩ := withhold_law s.window c.spare back (by omega)
    exact ⟨r, ok⟩
  · obtain ⟨r, ok, _⟩ := reclaim_law s.window c.spare (by omega)
    exact ⟨r, ok⟩

/-- All streams together stay inside the budget `new` was given, which must cover a window and a
send slot for each of `slots` places, the allowance and the pool. An ended stream counts its unread
bytes, for no more can arrive. Any other counts its whole window, its loan and a send slot. -/
theorem shared_budget {budget : Nat} (funded : slots * (W + Q) + T + pool.toNat ≤ budget) :
    (c.streams.map (storage c)).sum + c.spare.toNat ≤ budget ∧ c.streams.length ≤ 2 * slots := by
  have inv := reachable_inv reached
  have sum : ∀ l : List Stream, (∀ s ∈ l, total c s = W + s.window.extra.toNat) →
      (l.map (storage c)).sum ≤ weigh l + lent l := by
    intro l h
    induction l with
    | nil => simp
    | cons x r ih =>
      have := h x (List.mem_cons_self ..)
      have := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
      have : x.window.extra.toNat ≤ backing x.window := by simp only [backing]; split <;> omega
      have : storage c x ≤ weight x + backing x.window := by
        simp only [storage, weight]
        split <;> omega
      simp only [weigh, lent, List.map_cons, List.sum_cons] at *
      omega
  have := sum c.streams inv.funded
  have := inv.places
  have := inv.paid
  exact ⟨by omega, inv.admitted⟩

/-- However much is lent, a stream opens for either side with a whole window while there is room, no
other stream changes, and the budget still holds. -/
theorem slot_opens {budget : Nat} (funded : slots * (W + Q) + T + pool.toNat ≤ budget)
    (room : Room slots c) :
    (∃ d, Step slots pool c d ∧ d.streams = c.streams ++ [fresh c.next] ∧
      (d.streams.map (storage d)).sum ≤ budget) ∧
    (∀ id, c.left.toNat = 0 → id % 2 ≠ c.side → id ∉ c.used →
      ∃ d, Step slots pool c d ∧ d.streams = c.streams ++ [fresh id] ∧
        (d.streams.map (storage d)).sum ≤ budget) ∧
    ∀ id, (fresh id).window.credit.toNat = W := by
  refine ⟨⟨_, .openLocal room, rfl, ?_⟩, fun id z side unused =>
    ⟨_, .openRemote z side unused room, rfl, ?_⟩, fun _ => rfl⟩
  · exact Nat.le_trans (Nat.le_add_right _ _)
      (shared_budget (.step reached (.openLocal room)) funded).1
  · exact Nat.le_trans (Nat.le_add_right _ _)
      (shared_budget (.step reached (.openRemote z side unused room)) funded).1

omit reached in
/-- Ended streams with little left to read keep nobody out, whether or not the caller has let go of
them: a place is free as soon as fewer than `slots` streams are still going. -/
theorem ended_leave_room (small : slots * (W + Q) + T < 2 ^ 64)
    (going : (c.streams.filter (!over ·)).length < slots)
    (read : ((c.streams.filter over).map (·.window.buffered.toNat)).sum ≤ T)
    (rows : c.streams.length < 2 * slots) : Room slots c := by
  have sum : ∀ l : List Stream, weigh l ≤ (l.filter (!over ·)).length * (W + Q) +
      ((l.filter over).map (·.window.buffered.toNat)).sum := by
    intro l
    induction l with
    | nil => simp [weigh]
    | cons x r ih =>
      by_cases o : over x = true
      · simp only [weigh, weight, List.map_cons, List.sum_cons, List.filter_cons, o, ite_true,
          Bool.not_true, Bool.false_eq_true, ite_false] at ih ⊢
        omega
      · simp only [weigh, weight, List.map_cons, List.sum_cons, List.filter_cons, o, ite_true,
          Bool.not_false, Bool.false_eq_true, ite_false, List.length_cons] at ih ⊢
        omega
  have := sum c.streams
  have least : weigh c.streams + (W + Q) ≤ slots * (W + Q) + T := by omega
  exact ⟨rows, fits_from least small⟩

/-- Credit the peer has heard of is never taken back. Only a header that spends it lowers it, and
a loan that ends leaves it as it is. -/
theorem sent_credit_stays {d : Conn} (step : Step slots pool c d) {s t : Stream}
    (hs : s ∈ c.streams) (ht : t ∈ d.streams) (same : t.id = s.id) :
    s.window.credit.toNat ≤ t.window.credit.toNat ∨
      d.receiving = s.id ∧ t.window.credit.toNat + d.left.toNat = s.window.credit.toNat := by
  have inv := reachable_inv reached
  have kept : ∀ {u : Stream}, u ∈ c.streams → u.id = s.id → u = s := fun hu e =>
    same_stream inv.unique hu hs e
  have opened : ∀ {id}, ¬ Issued c id → t ∈ c.streams ++ [fresh id] →
      s.window.credit.toNat ≤ t.window.credit.toNat := by
    intro id new h
    rcases List.mem_append.mp h with old | h
    · exact Nat.le_of_eq (kept old same ▸ rfl)
    · cases List.mem_singleton.mp h
      have e : s.id = id := same.symm
      exact absurd (e ▸ inv.issued s hs) new
  have changed : ∀ {u : Stream} {f : Stream → Stream}, u ∈ c.streams → t ∈ set c.streams u.id f →
      (∀ x, (f x).id = x.id) → u.window.credit.toNat ≤ (f u).window.credit.toNat →
      s.window.credit.toNat ≤ t.window.credit.toNat := by
    intro u f hu h ids grows
    rcases mem_set h with ⟨x, hx, e, rfl⟩ | ⟨old, _⟩
    · have a := same_stream inv.unique hx hu e
      have b := kept hx ((ids x).symm.trans same)
      subst a
      subst b
      exact grows
    · exact Nat.le_of_eq (kept old same ▸ rfl)
  cases step with
  | openLocal => exact .inl (opened (by have := inv.parity; simp [Issued, this]) ht)
  | openRemote _ side unused =>
    exact .inl (opened (by simpa only [Issued, side, ite_false] using unused) ht)
  | refuseRemote | drainHeader | drainBody => exact .inl (Nat.le_of_eq (kept ht same ▸ rfl))
  | @header u n v _ hu _ _ ok =>
    have law := admit_law u.window n
    rw [ok] at law
    rcases mem_set ht with ⟨x, hx, e, rfl⟩ | ⟨old, _⟩
    · have a := same_stream inv.unique hx hu e
      have b := kept hx same
      subst a
      subst b
      exact .inr ⟨rfl, law.1⟩
    · exact .inl (Nat.le_of_eq (kept old same ▸ rfl))
  | body hu here split ok =>
    have p := parts inv hu
    have b := bounded inv hu
    simp only [arriving, here, ite_true] at p
    exact .inl (changed hu ht (fun _ => rfl)
      (Nat.le_of_eq (congrArg UInt64.toNat (arrive_eq ok (by omega)).1.symm)))
  | recv hu _ ok =>
    have p := parts inv hu
    have b := bounded inv hu
    exact .inl (changed hu ht (fun _ => rfl)
      (Nat.le_of_eq (congrArg UInt64.toNat (read_eq ok (by omega)).2.1.symm)))
  | update hu _ _ ok =>
    have p := parts inv hu
    have b := bounded inv hu
    have := (grant_eq ok (by omega)).2.2.1
    exact .inl (changed hu ht (fun _ => rfl) (by simp only; omega))
  | finish _ hu | shut hu => exact .inl (changed hu ht (fun _ => rfl) (Nat.le_refl _))
  | reset _ hu _ => exact .inl (changed hu ht (fun _ => rfl) (Nat.le_refl _))
  | lend hu _ _ small ok =>
    have p := parts inv hu
    have b := bounded inv hu
    have := inv.small
    exact .inl (changed hu ht (fun _ => rfl)
      (Nat.le_of_eq (congrArg UInt64.toNat (lend_eq ok (by omega) (by omega) (by omega)).1.symm)))
  | withhold hu _ _ ok =>
    have b := bounded inv hu
    exact .inl (changed hu ht (fun _ => rfl)
      (Nat.le_of_eq (congrArg UInt64.toNat (withhold_eq ok (by omega)).1.symm)))
  | remove => exact .inl (Nat.le_of_eq (kept (List.mem_filter.mp ht).1 same ▸ rfl))

/-- Credit is returned once it is read. Unless an update is due, all but less than a frame of the
window is with the peer, arriving or unread. An update returns everything read so far. -/
theorem read_credit_returns {s : Stream} (hs : s ∈ c.streams) (live : s.live = true)
    (open_ : s.ended = false) :
    W + s.window.extra.toNat <
      s.window.credit.toNat + arriving c s.id + s.window.buffered.toNat + Q ∨
    ∃ v, grant s.window = .ok (some (v, s.window.consumed)) ∧
      v.credit.toNat + arriving c s.id + v.buffered.toNat = W + s.window.extra.toNat ∧
      Step slots pool c { c with streams := set c.streams s.id ({ · with window := v }) } := by
  have p := conserved reached hs
  have b := bounded (reachable_inv reached) hs
  have := (reachable_inv reached).dropped s hs live
  by_cases q : s.window.consumed.toNat < Q
  · exact .inl (by omega)
  · obtain ⟨v, ok, sum, same, _⟩ := (grant_law s.window (by omega)).2 (by omega)
    exact .inr ⟨v, ok, by rw [same]; omega, .update hs live open_ ok⟩

/-- A peer that has run out of credit is owed an update as soon as a frame of the window is free. -/
theorem blocked_peer_is_owed {s : Stream} (hs : s ∈ c.streams) (live : s.live = true)
    (open_ : s.ended = false) (blocked : s.window.credit.toNat = 0)
    (arrived : arriving c s.id = 0) (some_read : s.window.buffered.toNat + Q ≤ W) :
    ∃ v, grant s.window = .ok (some (v, s.window.consumed)) ∧ Q ≤ v.credit.toNat ∧
      Step slots pool c { c with streams := set c.streams s.id ({ · with window := v }) } := by
  rcases read_credit_returns reached hs live open_ with _ | ⟨v, ok, sum, step⟩
  · omega
  · have := conserved reached hs
    have := bounded (reachable_inv reached) hs
    have := grant_eq ok (by omega)
    exact ⟨v, ok, by omega, step⟩

end reached

example {slots : Nat} (funded : slots * (W + Q) + T + (P - T) ≤ 16 * 1024 * 1024) : slots ≤ 48 := by omega

/-- What `backing` charges beside the bytes covers their blocks: unread bytes past `W` fill
`whole` blocks and parts of a first and a last one, and the table of blocks takes at most one. -/
theorem blocks_fit {w : Window} {first whole last table : Nat} (lent : w.extra.toNat ≠ 0)
    (unread : first + whole * Q + last ≤ w.extra.toNat) (small : table ≤ Q) :
    (whole + 2) * Q + table ≤ backing w := by
  simp only [backing, lent, ite_false]
  omega

def due (s : Stream) : Bool := s.live && !s.ended && Q ≤ s.window.consumed.toNat

def owed (c : Conn) : Nat := (c.streams.filter due).length

theorem one_fewer {l : List Stream} (unique : (l.map (·.id)).Nodup) {s : Stream} (hs : s ∈ l)
    {f : Stream → Stream} (was : due s = true) (now : due (f s) = false) :
    ((set l s.id f).filter due).length + 1 = (l.filter due).length := by
  induction l with
  | nil => cases hs
  | cons x r ih =>
    simp only [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp hs with e | hs
    · subst e
      have absent : ∀ t ∈ r, t.id ≠ s.id := fun t ht e =>
        unique.1 (e ▸ List.mem_map_of_mem (f := (·.id)) ht)
      have := set_absent (f := f) absent
      simp only [set, List.map_cons, ite_true] at this ⊢
      simp [this, was, now]
    · have ne : x.id ≠ s.id := fun e => unique.1 (e ▸ List.mem_map_of_mem (f := (·.id)) hs)
      have := ih unique.2 hs
      simp only [set, List.map_cons, ne, ite_false] at this ⊢
      by_cases d : due x = true
      · simp [d]
        omega
      · simp [d]
        omega

/-- Consecutive updates with no read between them. -/
inductive Updates (slots : Nat) (pool : UInt64) : Nat → Conn → Conn → Prop
  | none {c} : Updates slots pool 0 c c
  | more {n c s v} {d : UInt64} {e} : s ∈ c.streams → s.live = true → s.ended = false →
      grant s.window = .ok (some (v, d)) →
      Updates slots pool n { c with streams := set c.streams s.id ({ · with window := v }) } e →
      Updates slots pool (n + 1) c e

/-- Whatever order serves them, at most one update per stream is sent before none is due. -/
theorem updates_end {slots n : Nat} {pool : UInt64} {c d : Conn} (inv : Inv slots pool c) (h : Updates slots pool n c d) :
    owed d + n = owed c ∧ n ≤ c.streams.length := by
  have count : owed d + n = owed c := by
    induction h with
    | none => rfl
    | @more n c s v d e hs live open_ ok rest ih =>
      have p := parts inv hs
      have b := bounded inv hs
      have g := grant_eq ok (by omega)
      have := one_fewer inv.unique hs (f := ({ · with window := v }))
        (by simp [due, live, open_, g.2.1]) (by simp [due, g.2.2.2.2.1])
      have := ih (step_keeps inv (.update hs live open_ ok))
      simp only [owed] at *
      omega
  have : owed c ≤ c.streams.length := List.length_filter_le _ _
  exact ⟨count, by omega⟩

/-! ## One direction between two engines

Both ends run the extracted arithmetic over an ordered carrier. `data` holds body lengths and
`updates` window updates still in flight. -/

structure Link where
  available : UInt64
  queued : UInt64
  data : List UInt64
  left : UInt64
  window : Window
  spare : UInt64
  updates : List UInt64

def sum (l : List UInt64) : Nat := (l.map UInt64.toNat).sum

inductive Move : Link → Link → Prop
  | send {l a k q} (offered) : spend l.available l.queued offered = (a, k) →
      q.toNat = l.queued.toNat + k.toNat → Move l { l with available := a, queued := q }
  | flush {l} : Move l { l with data := l.data ++ [l.queued], queued := 0 }
  | header {l n rest v} : l.left.toNat = 0 → l.data = n :: rest → admit l.window n = some v →
      Move l { l with data := rest, left := n, window := v }
  | body {l v} {k rest : UInt64} : rest.toNat + k.toNat = l.left.toNat →
      arrive l.window k = .ok v → Move l { l with left := rest, window := v }
  | recv {l v k} (limit) : yamux.read l.window limit = .ok (v, k) → Move l { l with window := v }
  | update {l v d} : grant l.window = .ok (some (v, d)) →
      Move l { l with window := v, updates := l.updates ++ [d] }
  | lend {l v} {more rest : UInt64} : more.toNat ≤ P →
      lend l.window l.spare more = .ok (some (v, rest)) → Move l { l with window := v, spare := rest }
  | withhold {l v} {back rest : UInt64} : withhold l.window l.spare back = .ok (some (v, rest)) →
      Move l { l with window := v, spare := rest }
  | widen {l d rest a} : l.updates = d :: rest →
      widen l.available l.queued d = .ok (some a) → Move l { l with available := a, updates := rest }

inductive Linked : Link → Prop
  | start {pool} : pool.toNat ≤ P → Linked ⟨262144, 0, [], 0, whole, pool, []⟩
  | move {l m} : Linked l → Move l m → Linked m

structure Agreed (l : Link) : Prop where
  receiver : held l.window + l.left.toNat = W + l.window.extra.toNat
  pool : backing l.window + l.spare.toNat ≤ P
  sender : l.available.toNat + l.queued.toNat + sum l.data + sum l.updates =
    l.window.credit.toNat
  slot : l.queued.toNat ≤ Q

theorem agreed {l : Link} (h : Linked l) : Agreed l := by
  induction h with
  | start small => exact ⟨rfl, by simpa [whole, backing] using small, rfl, by simp⟩
  | @move l m _ step ih =>
    obtain ⟨r, p, s, q⟩ := ih
    have x : l.window.extra.toNat ≤ backing l.window := by simp only [backing]; split <;> omega
    simp only [held] at r
    cases step with
    | send offered e grow =>
      have := spend_law l.available l.queued offered q
      simp only [e] at this
      exact ⟨r, p, by simp only; omega, by simp only; omega⟩
    | flush => exact ⟨r, p, by simp [sum] at s ⊢; omega, by simp⟩
    | @header n rest v z e ok =>
      have law := admit_law l.window n
      rw [ok] at law
      simp only [e, sum, List.map_cons, List.sum_cons] at s
      exact ⟨by simp only [held, law.2.1, law.2.2.1, law.2.2.2]; omega,
        by simpa only [backing, law.2.2.2] using p, by simp only [sum]; omega, q⟩
    | body split ok =>
      obtain ⟨h1, h2, h3, h4⟩ := arrive_eq ok (by omega)
      exact ⟨by simp only [held, h1, h3, h4]; omega, by simpa only [backing, h4] using p,
        by simp only [h1]; exact s, q⟩
    | recv limit ok =>
      obtain ⟨_, h1, h2, h3, h4⟩ := read_eq ok (by omega)
      exact ⟨by simp only [held, h1, h4]; omega, by simpa only [backing, h4] using p,
        by simp only [h1]; exact s, q⟩
    | update ok =>
      obtain ⟨h0, _, h1, h2, h3, h4⟩ := grant_eq ok (by omega)
      subst h0
      exact ⟨by simp only [held, h2, h4]; omega, by simpa only [backing, h4] using p,
        by simp [sum] at s ⊢; omega, q⟩
    | lend small ok =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := lend_eq ok small (by omega) (by omega)
      exact ⟨by simp only [held, h1, h2]; omega, by simp only; omega, by simp only [h1]; exact s, q⟩
    | withhold ok =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := withhold_eq ok (by omega)
      exact ⟨by simp only [held, h1, h2]; omega, by simp only; omega, by simp only [h1]; exact s, q⟩
    | @widen d rest a e ok =>
      simp only [e, sum, List.map_cons, List.sum_cons] at s
      obtain ⟨v, e2, law⟩ := widen_law l.available l.queued d (by omega) q (by omega)
      cases e2.symm.trans ok
      exact ⟨r, p, by simp only [sum]; omega, q⟩

/-- One end's credit is always accounted for somewhere on the way to the other end and back. -/
theorem round_trip {l : Link} (h : Linked l) :
    l.available.toNat + l.queued.toNat + sum l.data + l.left.toNat + l.window.buffered.toNat +
      l.window.consumed.toNat + sum l.updates = W + l.window.extra.toNat := by
  have := agreed h
  have r := this.receiver
  have := this.sender
  simp only [held] at r
  omega

/-- Neither engine ever refuses the other's data or updates over credit. -/
theorem never_refused {l : Link} (h : Linked l) {n : UInt64} {rest : List UInt64} :
    (l.data = n :: rest → admit l.window n ≠ none) ∧
    (l.updates = n :: rest → ∃ a, widen l.available l.queued n = .ok (some a)) := by
  have r := round_trip h
  have s := (agreed h).sender
  have p := (agreed h).pool
  have x : l.window.extra.toNat ≤ backing l.window := by simp only [backing]; split <;> omega
  constructor
  · intro e no
    have law := admit_law l.window n
    rw [no] at law
    simp only [e, sum, List.map_cons, List.sum_cons] at s
    omega
  · intro e
    simp only [e, sum, List.map_cons, List.sum_cons] at r
    obtain ⟨v, ok, law⟩ := widen_law l.available l.queued n (by omega) (agreed h).slot (by omega)
    cases v with
    | some a => exact ⟨a, ok⟩
    | none => exact absurd law (by omega)

/-! ## Broken arithmetic fails the laws the proof rests on -/

/-- Takes credit without checking it, so a peer can overrun its window. -/
theorem unchecked_admit_fails :
    ¬ AdmitLaw fun w n => some { w with credit := w.credit - n } := by
  intro h
  exact absurd (h ⟨0, 0, 0, 0⟩ 1).1 (by decide)

/-- Forgets that the bytes were read, so their credit is never returned. -/
theorem losing_read_fails : ¬ ReadLaw fun w limit =>
    .ok (if limit ≤ w.buffered then ({ w with buffered := w.buffered - limit }, limit)
      else ({ w with buffered := 0 }, w.buffered)) := by
  intro h
  obtain ⟨_, _, e, _, _, _, bad, _⟩ := h ⟨0, 1, 0, 0⟩ 1 (by decide)
  cases e
  exact absurd bad (by decide)

/-- Leaves the returned bytes pending, so the next update returns them again. -/
theorem repeating_grant_fails :
    ¬ GrantLaw fun w => .ok (if w.consumed < 16384 then none
      else some ({ w with credit := w.credit + w.consumed }, w.consumed)) := by
  intro h
  obtain ⟨_, e, _, _, bad, _⟩ := (h ⟨0, 0, 16384, 0⟩ (by decide)).2 (by decide)
  cases e
  exact absurd bad (by decide)

/-- Returns the unread bytes of a reset stream as if they had been read. -/
theorem refunding_discard_fails :
    ¬ DiscardLaw fun w => { w with buffered := 0, consumed := w.consumed + w.buffered } := by
  intro h
  exact absurd (h ⟨0, 1, 0, 0⟩).2.2.1 (by decide)

/-- Lends without paying for it, so all streams together can pass the budget. -/
theorem free_lend_fails : ¬ LendLaw fun w spare more => .ok (if more = 0 then none
    else some ({ w with consumed := w.consumed + more, extra := w.extra + more }, spare)) := by
  intro h
  obtain ⟨_, e, bad⟩ := h ⟨0, 0, 0, 0⟩ 0 1 (by decide) (by decide) (by decide)
  cases e
  exact absurd bad.2.2.2.2 (by decide)

/-- Ends a loan with credit that the peer may already be spending. -/
theorem revoking_withhold_fails : ¬ WithholdLaw fun w spare back => .ok (if back = 0 then none
    else some ({ w with credit := w.credit - back, extra := w.extra - back }, spare + back)) := by
  intro h
  obtain ⟨_, e, bad⟩ := h ⟨2, 0, 2, 2⟩ 0 1 (by decide)
  cases e
  exact absurd bad.1 (by decide)

/-- Lets a stream in without its own place, so all streams together can pass the budget. -/
theorem crowded_fits_fails : ¬ FitsLaw fun taken places => .ok (decide (taken ≤ places + 65536)) := by
  intro h
  obtain ⟨_, e, bad⟩ := h 65536 0 (by decide) (by decide)
  have := bad.mp (Except.ok.inj e ▸ (by decide))
  exact absurd this (by decide)

/-- Forgets unread bytes that no loan pays for. -/
theorem forgetful_leftover_fails : ¬ LeftoverLaw fun _ _ => .ok 0 := by
  intro h
  obtain ⟨_, e, bad⟩ := h ⟨0, 0, 0, 0⟩ 1 (by decide)
  cases e
  exact absurd bad (by decide)

/-- Ignores queued bytes, so a window can pass the 32-bit limit. -/
theorem forgetful_widen_fails : ¬ WidenLaw fun a _ n =>
    .ok (if n + a > 4294967295 then none else some (a + n)) := by
  intro h
  obtain ⟨_, e, bad⟩ := h 4294967295 1 0 (by decide) (by decide) (by decide)
  cases e
  exact absurd bad.2 (by decide)

end YamuxCredit

open Lean Elab Command in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut theorems : Nat := 0
  for (name, info) in (← getEnv).constants.map₂.toList do
    unless `YamuxCredit |>.isPrefixOf name do continue
    if let .thmInfo _ := info then
      theorems := theorems + 1
      for used in ← liftCoreM (collectAxioms name) do
        unless allowed.contains used do throwError "{name} depends on {used}"
  if theorems == 0 then throwError "the axiom audit found no theorem"
  logInfo m!"axiom audit: {theorems} theorems"
