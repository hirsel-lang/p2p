import Credit
import Lean.Elab.Command

set_option warningAsError true

/-! Conservation of Yamux receive credit, over the arithmetic extracted from
`src/credit.hirsel`. The README beside this file says what is modelled by hand. -/

namespace YamuxCredit
open «hirsel.ai/p2p» «hirsel.ai/p2p».yamux

local notation "W" => (262144 : Nat)
local notation "Q" => (16384 : Nat)

def held (w : Window) : Nat := w.credit.toNat + w.buffered.toNat + w.consumed.toNat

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

/-- Each law is a predicate on an implementation, so that a broken one can be shown to fail it. -/
def AdmitLaw (f : Window → UInt64 → Option Window) : Prop :=
  ∀ w n, match f w n with
    | some v => v.credit.toNat + n.toNat = w.credit.toNat ∧
        v.buffered = w.buffered ∧ v.consumed = w.consumed
    | none => w.credit.toNat < n.toNat

def ArriveLaw (f : Window → UInt64 → Except Hirsel.Cause Window) : Prop :=
  ∀ w n, w.buffered.toNat + n.toNat < 2 ^ 64 → ∃ v, f w n = .ok v ∧
    v.credit = w.credit ∧ v.buffered.toNat = w.buffered.toNat + n.toNat ∧ v.consumed = w.consumed

def ReadLaw (f : Window → UInt64 → Except Hirsel.Cause (Window × UInt64)) : Prop :=
  ∀ w limit, w.consumed.toNat + w.buffered.toNat < 2 ^ 64 → ∃ v k, f w limit = .ok (v, k) ∧
    k.toNat = min limit.toNat w.buffered.toNat ∧ v.credit = w.credit ∧
    v.buffered.toNat + k.toNat = w.buffered.toNat ∧
    v.consumed.toNat = w.consumed.toNat + k.toNat

def GrantLaw (f : Window → Except Hirsel.Cause (Option (Window × UInt64))) : Prop :=
  ∀ w, w.credit.toNat + w.consumed.toNat < 2 ^ 64 →
    (w.consumed.toNat < Q → f w = .ok none) ∧
    (Q ≤ w.consumed.toNat → ∃ v, f w = .ok (some (v, w.consumed)) ∧
      v.credit.toNat = w.credit.toNat + w.consumed.toNat ∧ v.buffered = w.buffered ∧
      v.consumed.toNat = 0)

def DiscardLaw (f : Window → Window) : Prop :=
  ∀ w, (f w).credit = w.credit ∧ (f w).buffered.toNat = 0 ∧ (f w).consumed = w.consumed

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
  | some c => exact ⟨sub_some h, rfl, rfl⟩
  | none => exact sub_none h

theorem arrive_law : ArriveLaw arrive := by
  intro w n h
  obtain ⟨c, hc, sum⟩ := add_ok h
  exact ⟨⟨w.credit, c, w.consumed⟩, by simp [arrive, hc, bind, Except.bind, pure, Except.pure],
    rfl, sum, rfl⟩

theorem read_law : ReadLaw yamux.read := by
  intro w limit h
  unfold yamux.read
  cases e : Hirsel.int.checked_sub w.buffered limit with
  | some rest =>
    have s := sub_some e
    obtain ⟨c, hc, sum⟩ := add_ok (a := w.consumed) (b := limit) (by omega)
    exact ⟨⟨w.credit, rest, c⟩, limit, by simp [hc, bind, Except.bind, pure, Except.pure],
      by omega, rfl, s, sum⟩
  | none =>
    have s := sub_none e
    obtain ⟨c, hc, sum⟩ := add_ok h
    exact ⟨⟨w.credit, 0, c⟩, w.buffered, by simp [hc, bind, Except.bind, pure, Except.pure],
      by omega, rfl, by simp, sum⟩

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
    exact ⟨⟨c, w.buffered, 0⟩, by simp [grant, this, hc, bind, Except.bind, pure, Except.pure],
      sum, rfl, by simp⟩

theorem discard_law : DiscardLaw discard := fun _ => ⟨rfl, rfl, rfl⟩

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

`left` body bytes are still to arrive for the stream `receiving`. `lost` is what a reset dropped
unread. It exists only here: the code forgets those bytes and never returns their credit. -/

structure Stream where
  id : Nat
  window : Window
  lost : Nat
  live : Bool
  ended : Bool

/-- `side` is the parity of locally opened IDs and `next` the next of them. `used` holds the IDs the
peer has opened, in any order, and 0, which names the session. -/
structure Conn where
  streams : List Stream
  left : UInt64
  receiving : Nat
  side : Nat
  next : Nat
  used : List Nat

def set (streams : List Stream) (id : Nat) (f : Stream → Stream) : List Stream :=
  streams.map fun s => if s.id = id then f s else s

def fresh (id : Nat) : Stream := ⟨id, whole, 0, true, false⟩

/-- Every change `receive.hirsel` and `yamux.hirsel` make to a receive budget. `slots` is the
number of streams `new` funded. -/
inductive Step (slots : Nat) : Conn → Conn → Prop
  | openLocal {c} : c.streams.length < slots →
      Step slots c { c with streams := c.streams ++ [fresh c.next], next := c.next + 2 }
  | openRemote {c id} : c.left.toNat = 0 → id % 2 ≠ c.side → id ∉ c.used →
      c.streams.length < slots →
      Step slots c { c with streams := c.streams ++ [fresh id], used := id :: c.used }
  | refuseRemote {c id} : c.left.toNat = 0 → id % 2 ≠ c.side → id ∉ c.used →
      Step slots c { c with used := id :: c.used }
  | drainHeader {c n} : c.left.toNat = 0 → n.toNat ≤ W →
      Step slots c { c with left := n, receiving := 0 }
  | header {c s n v} : c.left.toNat = 0 → s ∈ c.streams → s.live = true → s.ended = false →
      admit s.window n = some v →
      Step slots c { c with
        streams := set c.streams s.id ({ · with window := v }), left := n, receiving := s.id }
  | body {c s} {k rest : UInt64} {v} : s ∈ c.streams → s.id = c.receiving →
      rest.toNat + k.toNat = c.left.toNat → arrive s.window k = .ok v →
      Step slots c { c with streams := set c.streams s.id ({ · with window := v }), left := rest }
  | drainBody {c} {k rest : UInt64} : (∀ s ∈ c.streams, s.id ≠ c.receiving) →
      rest.toNat + k.toNat = c.left.toNat → Step slots c { c with left := rest }
  | recv {c s limit v k} : s ∈ c.streams → s.live = true → yamux.read s.window limit = .ok (v, k) →
      Step slots c { c with streams := set c.streams s.id ({ · with window := v }) }
  | update {c s v} {d : UInt64} : s ∈ c.streams → s.live = true → s.ended = false →
      grant s.window = .ok (some (v, d)) →
      Step slots c { c with streams := set c.streams s.id ({ · with window := v }) }
  | finish {c s} : s ∈ c.streams →
      Step slots c { c with streams := set c.streams s.id ({ · with ended := true }) }
  | reset {c s} : c.left.toNat = 0 → s ∈ c.streams → s.live = true →
      Step slots c { c with streams := set c.streams s.id fun s =>
        { s with
          window := discard s.window, lost := s.lost + s.window.buffered.toNat, live := false } }
  | remove {c id} : Step slots c { c with streams := c.streams.filter (·.id ≠ id) }

inductive Reachable (slots : Nat) : Conn → Prop
  | client : Reachable slots ⟨[], 0, 0, 1, 1, [0]⟩
  | server : Reachable slots ⟨[], 0, 0, 0, 2, [0]⟩
  | step {c d} : Reachable slots c → Step slots c d → Reachable slots d

def arriving (c : Conn) (id : Nat) : Nat := if id = c.receiving then c.left.toNat else 0

/-- Credit the peer holds, body still arriving, unread, waiting to be returned, lost to a reset. -/
def total (c : Conn) (s : Stream) : Nat := held s.window + arriving c s.id + s.lost

def Issued (c : Conn) (id : Nat) : Prop := if id % 2 = c.side then id < c.next else id ∈ c.used

structure Inv (slots : Nat) (c : Conn) : Prop where
  funded : ∀ s ∈ c.streams, total c s = W
  dropped : ∀ s ∈ c.streams, s.live = true → s.lost = 0
  unique : (c.streams.map (·.id)).Nodup
  issued : ∀ s ∈ c.streams, Issued c s.id
  real : ∀ s ∈ c.streams, s.id ≠ 0
  known : Issued c c.receiving
  parity : c.next % 2 = c.side
  some_next : 0 < c.next
  session : 0 ∈ c.used
  admitted : c.streams.length ≤ slots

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

/-- A change to one stream and to the arriving body keeps the invariant when that stream still
adds up and no other stream had body arriving before or after. -/
theorem change {slots : Nat} {c : Conn} (inv : Inv slots c) {s : Stream} (hs : s ∈ c.streams)
    {f : Stream → Stream} (keep : ∀ t, (f t).id = t.id) {left : UInt64} {receiving : Nat}
    (adds : held (f s).window + (if s.id = receiving then left.toNat else 0) + (f s).lost = W)
    (others : ∀ id, id ≠ s.id → (if id = receiving then left.toNat else 0) = arriving c id)
    (known : Issued c receiving) (dropped : (f s).live = true → (f s).lost = 0) :
    Inv slots { c with streams := set c.streams s.id f, left, receiving } where
  funded t ht := by
    rcases mem_set ht with ⟨u, hu, e, rfl⟩ | ⟨old, ne⟩
    · cases same_stream inv.unique hu hs e
      simp only [total, arriving, keep]
      exact adds
    · have := inv.funded t old
      simp only [total, arriving] at this ⊢
      rw [others t.id ne]
      exact this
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
    show (set c.streams s.id f).length ≤ slots
    simpa [set] using inv.admitted

theorem issued_later {c : Conn} {next i : Nat} {used : List Nat}
    (grows : c.next ≤ next ∧ c.used ⊆ used) (h : Issued c i) : Issued { c with next, used } i := by
  unfold Issued at h ⊢
  by_cases p : i % 2 = c.side <;> simp only [p, ite_true, ite_false] at h ⊢
  · omega
  · exact grows.2 h

/-- A new stream starts with a whole window and an ID no stream or body has used. -/
theorem opened {slots : Nat} {c : Conn} (inv : Inv slots c) {id next : Nat}
    {used : List Nat} (new : ¬ Issued c id) (grows : c.next ≤ next ∧ c.used ⊆ used) (parity : next % 2 = c.side)
    (now : if id % 2 = c.side then id < next else id ∈ used) (room : c.streams.length < slots)
    (real : id ≠ 0) :
    Inv slots { c with streams := c.streams ++ [fresh id], next, used } := by
  have older : ∀ i, Issued c i → Issued { c with next, used } i := fun _ => issued_later grows
  refine ⟨?_, ?_, ?_, ?_, ?_, older _ inv.known, parity,
    Nat.lt_of_lt_of_le inv.some_next grows.1, grows.2 inv.session, by simpa using Nat.succ_le_of_lt room⟩
  · intro s hs
    rcases List.mem_append.mp hs with old | hs
    · exact inv.funded s old
    · cases List.mem_singleton.mp hs
      have : id ≠ c.receiving := fun e => new (e ▸ inv.known)
      simp only [total, arriving, fresh, this, ite_false]
      rfl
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

theorem parts {slots : Nat} {c : Conn} (inv : Inv slots c) {s : Stream} (hs : s ∈ c.streams) :
    s.window.credit.toNat + s.window.buffered.toNat + s.window.consumed.toNat +
      arriving c s.id + s.lost = W := inv.funded s hs

theorem arrive_eq {w v : Window} {n : UInt64} (ok : arrive w n = .ok v)
    (fits : w.buffered.toNat + n.toNat < 2 ^ 64) :
    v.credit = w.credit ∧ v.buffered.toNat = w.buffered.toNat + n.toNat ∧
      v.consumed = w.consumed := by
  obtain ⟨_, e, h⟩ := arrive_law w n fits
  cases e.symm.trans ok
  exact h

theorem read_eq {w v : Window} {limit k : UInt64} (ok : yamux.read w limit = .ok (v, k))
    (fits : w.consumed.toNat + w.buffered.toNat < 2 ^ 64) :
    k.toNat = min limit.toNat w.buffered.toNat ∧ v.credit = w.credit ∧
      v.buffered.toNat + k.toNat = w.buffered.toNat ∧
      v.consumed.toNat = w.consumed.toNat + k.toNat := by
  obtain ⟨_, _, e, h⟩ := read_law w limit fits
  cases e.symm.trans ok
  exact h

theorem grant_eq {w v : Window} {d : UInt64} (ok : grant w = .ok (some (v, d)))
    (fits : w.credit.toNat + w.consumed.toNat < 2 ^ 64) :
    d = w.consumed ∧ Q ≤ w.consumed.toNat ∧ v.credit.toNat = w.credit.toNat + w.consumed.toNat ∧
      v.buffered = w.buffered ∧ v.consumed.toNat = 0 := by
  obtain ⟨few, enough⟩ := grant_law w fits
  by_cases q : w.consumed.toNat < Q
  · cases (few q).symm.trans ok
  · obtain ⟨_, e, h⟩ := enough (by omega)
    cases e.symm.trans ok
    exact ⟨rfl, by omega, h⟩

theorem step_keeps {slots : Nat} {c d : Conn} (inv : Inv slots c) (h : Step slots c d) :
    Inv slots d := by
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
    exact ⟨inv.funded, inv.dropped, inv.unique, fun s hs => issued_later grows (inv.issued s hs), inv.real,
      issued_later grows inv.known,
      inv.parity, inv.some_next, grows.2 inv.session, inv.admitted⟩
  | drainHeader z small =>
    have zero : Issued c 0 := by
      unfold Issued
      split
      · exact inv.some_next
      · exact inv.session
    refine ⟨?_, inv.dropped, inv.unique, inv.issued, inv.real, zero, inv.parity,
      inv.some_next, inv.session, inv.admitted⟩
    intro s hs
    have := inv.funded s hs
    rw [total, idle z] at this
    simpa [total, arriving, inv.real s hs] using this
  | @header s n v z hs live _ ok =>
    have law := admit_law s.window n
    rw [ok] at law
    have p := parts inv hs
    rw [idle z] at p
    refine change inv hs (by intro _; rfl) ?_ ?_ (inv.issued _ hs)
      (by simpa using inv.dropped _ hs)
    · simp only [held, ite_true, law.2.1, law.2.2]
      omega
    · intro id ne
      simp [ne, idle z]
  | body hs same split ok =>
    have p := parts inv hs
    simp only [arriving, same, ite_true] at p
    obtain ⟨h1, h2, h3⟩ := arrive_eq ok (by omega)
    refine change inv hs (by intro _; rfl) ?_ ?_ inv.known (by simpa using inv.dropped _ hs)
    · simp only [held, same, ite_true, h1, h3]
      omega
    · intro id ne
      simp [arriving, same ▸ ne]
  | drainBody none split =>
    refine ⟨?_, inv.dropped, inv.unique, inv.issued, inv.real, inv.known,
      inv.parity, inv.some_next, inv.session, inv.admitted⟩
    intro s hs
    have := inv.funded s hs
    simpa [total, arriving, none s hs] using this
  | recv hs live ok =>
    have p := parts inv hs
    obtain ⟨_, h1, h2, h3⟩ := read_eq ok (by omega)
    refine change inv hs (by intro _; rfl) ?_ (fun _ _ => rfl) inv.known (by simpa using inv.dropped _ hs)
    simp only [held, h1]
    simp only [arriving] at p
    omega
  | update hs live _ ok =>
    have p := parts inv hs
    obtain ⟨_, _, h1, h2, h3⟩ := grant_eq ok (by omega)
    refine change inv hs (by intro _; rfl) ?_ (fun _ _ => rfl) inv.known (by simpa using inv.dropped _ hs)
    simp only [held, h2]
    simp only [arriving] at p
    omega
  | finish hs =>
    have p := parts inv hs
    refine change inv hs (by intro _; rfl) ?_ (fun _ _ => rfl) inv.known
      (by simpa using inv.dropped _ hs)
    simp only [held]
    simp only [arriving] at p
    omega
  | reset z hs live =>
    have p := parts inv hs
    have law := discard_law
    refine change inv hs (by intro _; rfl) ?_ (fun _ _ => rfl) inv.known (by simp)
    simp only [held, law _]
    simp only [arriving] at p
    omega
  | remove =>
    refine ⟨fun s hs => inv.funded s (List.mem_filter.mp hs).1,
      fun s hs => inv.dropped s (List.mem_filter.mp hs).1,
      inv.unique.sublist ((List.filter_sublist).map _),
      fun s hs => inv.issued s (List.mem_filter.mp hs).1,
      fun s hs => inv.real s (List.mem_filter.mp hs).1, inv.known, inv.parity, inv.some_next, inv.session,
      Nat.le_trans (List.length_filter_le _ _) inv.admitted⟩

theorem reachable_inv {slots : Nat} {c : Conn} (h : Reachable slots c) : Inv slots c := by
  induction h with
  | client => exact ⟨by simp, by simp, by simp, by simp, by simp, by simp [Issued], rfl, by simp, by simp, by simp⟩
  | server => exact ⟨by simp, by simp, by simp, by simp, by simp, by simp [Issued], rfl, by simp, by simp, by simp⟩
  | step _ s ih => exact step_keeps ih s

/-! ## What follows for every reachable connection -/

section reached
variable {slots : Nat} {c : Conn} (reached : Reachable slots c)
include reached

/-- Nothing is lost, duplicated or issued twice. Every term is a natural number, and
`arithmetic_never_faults` rules out wrapping in the code. -/
theorem conserved {s : Stream} (hs : s ∈ c.streams) :
    s.window.credit.toNat + arriving c s.id + s.window.buffered.toNat +
      s.window.consumed.toNat + s.lost = W := by
  have := parts (reachable_inv reached) hs
  omega

/-- The code's additions cannot overflow, an update fits its 32-bit field, and arriving bytes
fit the ring beside unread ones. -/
theorem arithmetic_never_faults {s : Stream} (hs : s ∈ c.streams) :
    (∀ k : UInt64, s.id = c.receiving → k.toNat ≤ c.left.toNat →
      ∃ v, arrive s.window k = .ok v ∧ v.buffered.toNat ≤ W) ∧
    (∀ limit, ∃ r, yamux.read s.window limit = .ok r) ∧
    ∃ r, grant s.window = .ok r ∧ ∀ v d, r = some (v, d) →
      v.credit.toNat ≤ W ∧ d.toNat < 2 ^ 32 := by
  have p := conserved reached hs
  refine ⟨?_, ?_, ?_⟩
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

/-- All streams together stay inside the budget `new` was given, which must cover a window and
a send slot for each of `slots` streams. -/
theorem shared_budget {budget : Nat} (funded : slots * (W + Q) ≤ budget) :
    (c.streams.map (total c)).sum = c.streams.length * W ∧
      (c.streams.map (total c)).sum + slots * Q ≤ budget := by
  have inv := reachable_inv reached
  have sum : ∀ l : List Stream, (∀ s ∈ l, total c s = W) → (l.map (total c)).sum = l.length * W := by
    intro l h
    induction l with
    | nil => rfl
    | cons x r ih =>
      have := h x (List.mem_cons_self ..)
      have := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have := sum c.streams inv.funded
  have := inv.admitted
  exact ⟨by assumption, by omega⟩

/-- Credit is returned once it is read. Unless an update is due, all but less than a frame of the
window is with the peer, arriving or unread. An update returns everything read so far. -/
theorem read_credit_returns {s : Stream} (hs : s ∈ c.streams) (live : s.live = true)
    (open_ : s.ended = false) :
    W < s.window.credit.toNat + arriving c s.id + s.window.buffered.toNat + Q ∨
    ∃ v, grant s.window = .ok (some (v, s.window.consumed)) ∧
      v.credit.toNat + arriving c s.id + v.buffered.toNat = W ∧
      Step slots c { c with streams := set c.streams s.id ({ · with window := v }) } := by
  have p := conserved reached hs
  have := (reachable_inv reached).dropped s hs live
  by_cases q : s.window.consumed.toNat < Q
  · exact .inl (by omega)
  · obtain ⟨v, ok, sum, same, _⟩ := (grant_law s.window (by omega)).2 (by omega)
    exact .inr ⟨v, ok, by rw [same]; omega, .update hs live open_ ok⟩

/-- A peer that has run out of credit is owed an update as soon as a frame of the ring is free. -/
theorem blocked_peer_is_owed {s : Stream} (hs : s ∈ c.streams) (live : s.live = true)
    (open_ : s.ended = false) (blocked : s.window.credit.toNat = 0)
    (arrived : arriving c s.id = 0) (some_read : s.window.buffered.toNat + Q ≤ W) :
    ∃ v, grant s.window = .ok (some (v, s.window.consumed)) ∧ Q ≤ v.credit.toNat ∧
      Step slots c { c with streams := set c.streams s.id ({ · with window := v }) } := by
  rcases read_credit_returns reached hs live open_ with _ | ⟨v, ok, sum, step⟩
  · omega
  · have := conserved reached hs
    have := grant_eq ok (by omega)
    exact ⟨v, ok, by omega, step⟩

end reached

example {slots : Nat} (funded : slots * (W + Q) ≤ 16 * 1024 * 1024) : slots ≤ 60 := by omega

def due (s : Stream) : Bool := s.live && !s.ended && Q ≤ s.window.consumed.toNat

def owed (c : Conn) : Nat := (c.streams.filter due).length

theorem set_absent {l : List Stream} {id : Nat} {f : Stream → Stream}
    (h : ∀ s ∈ l, s.id ≠ id) : set l id f = l := by
  induction l with
  | nil => rfl
  | cons x r ih =>
    have := h x (List.mem_cons_self ..)
    have := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    simp_all [set]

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
inductive Updates (slots : Nat) : Nat → Conn → Conn → Prop
  | none {c} : Updates slots 0 c c
  | more {n c s v} {d : UInt64} {e} : s ∈ c.streams → s.live = true → s.ended = false →
      grant s.window = .ok (some (v, d)) →
      Updates slots n { c with streams := set c.streams s.id ({ · with window := v }) } e →
      Updates slots (n + 1) c e

/-- Whatever order serves them, at most one update per stream is sent before none is due. -/
theorem updates_end {slots n : Nat} {c d : Conn} (inv : Inv slots c) (h : Updates slots n c d) :
    owed d + n = owed c ∧ n ≤ slots := by
  have count : owed d + n = owed c := by
    induction h with
    | none => rfl
    | @more n c s v d e hs live open_ ok rest ih =>
      have p := parts inv hs
      have g := grant_eq ok (by omega)
      have := one_fewer inv.unique hs (f := ({ · with window := v }))
        (by simp [due, live, open_, g.2.1]) (by simp [due, g.2.2.2.2])
      have := ih (step_keeps inv (.update hs live open_ ok))
      simp only [owed] at *
      omega
  have : owed c ≤ c.streams.length := List.length_filter_le _ _
  have := inv.admitted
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
  | widen {l d rest a} : l.updates = d :: rest →
      widen l.available l.queued d = .ok (some a) → Move l { l with available := a, updates := rest }

inductive Linked : Link → Prop
  | start : Linked ⟨262144, 0, [], 0, whole, []⟩
  | move {l m} : Linked l → Move l m → Linked m

structure Agreed (l : Link) : Prop where
  receiver : held l.window + l.left.toNat = W
  sender : l.available.toNat + l.queued.toNat + sum l.data + sum l.updates =
    l.window.credit.toNat
  slot : l.queued.toNat ≤ Q

theorem agreed {l : Link} (h : Linked l) : Agreed l := by
  induction h with
  | start => exact ⟨rfl, rfl, by decide⟩
  | @move l m _ step ih =>
    obtain ⟨r, s, q⟩ := ih
    simp only [held] at r
    cases step with
    | send offered e grow =>
      have := spend_law l.available l.queued offered q
      simp only [e] at this
      exact ⟨r, by simp only; omega, by simp only; omega⟩
    | flush => exact ⟨r, by simp [sum] at s ⊢; omega, by simp⟩
    | @header n rest v z e ok =>
      have law := admit_law l.window n
      rw [ok] at law
      simp only [e, sum, List.map_cons, List.sum_cons] at s
      exact ⟨by simp only [held, law.2.1, law.2.2]; omega, by simp only [sum]; omega, q⟩
    | body split ok =>
      obtain ⟨h1, h2, h3⟩ := arrive_eq ok (by omega)
      exact ⟨by simp only [held, h1, h3]; omega, by simp only [h1]; exact s, q⟩
    | recv limit ok =>
      obtain ⟨_, h1, h2, h3⟩ := read_eq ok (by omega)
      exact ⟨by simp only [held, h1]; omega, by simp only [h1]; exact s, q⟩
    | update ok =>
      obtain ⟨h0, _, h1, h2, h3⟩ := grant_eq ok (by omega)
      subst h0
      exact ⟨by simp only [held, h2]; omega, by simp [sum] at s ⊢; omega, q⟩
    | @widen d rest a e ok =>
      simp only [e, sum, List.map_cons, List.sum_cons] at s
      obtain ⟨v, e2, law⟩ := widen_law l.available l.queued d (by omega) q (by omega)
      cases e2.symm.trans ok
      exact ⟨r, by simp only [sum]; omega, q⟩

/-- One end's credit is always accounted for somewhere on the way to the other end and back. -/
theorem round_trip {l : Link} (h : Linked l) :
    l.available.toNat + l.queued.toNat + sum l.data + l.left.toNat + l.window.buffered.toNat +
      l.window.consumed.toNat + sum l.updates = W := by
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
  exact absurd (h ⟨0, 0, 0⟩ 1).1 (by decide)

/-- Forgets that the bytes were read, so their credit is never returned. -/
theorem losing_read_fails : ¬ ReadLaw fun w limit =>
    .ok (if limit ≤ w.buffered then ({ w with buffered := w.buffered - limit }, limit)
      else ({ w with buffered := 0 }, w.buffered)) := by
  intro h
  obtain ⟨_, _, e, _, _, _, bad⟩ := h ⟨0, 1, 0⟩ 1 (by decide)
  cases e
  exact absurd bad (by decide)

/-- Leaves the returned bytes pending, so the next update returns them again. -/
theorem repeating_grant_fails :
    ¬ GrantLaw fun w => .ok (if w.consumed < 16384 then none
      else some ({ w with credit := w.credit + w.consumed }, w.consumed)) := by
  intro h
  obtain ⟨_, e, _, _, bad⟩ := (h ⟨0, 0, 16384⟩ (by decide)).2 (by decide)
  cases e
  exact absurd bad (by decide)

/-- Returns the unread bytes of a reset stream as if they had been read. -/
theorem refunding_discard_fails :
    ¬ DiscardLaw fun w => { w with buffered := 0, consumed := w.consumed + w.buffered } := by
  intro h
  exact absurd (h ⟨0, 1, 0⟩).2.2 (by decide)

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
