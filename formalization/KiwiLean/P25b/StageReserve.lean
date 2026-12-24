import KiwiLean.P25b.StripRules

/-! R408 §6. The invariant before stage k bounds every counter
below or at k, and permits elastic edges up through level k.
On a rigid strip above k the incoming history can be reused at
every node. Inserting a reset exactly at k changes none of the
counters already bounded. -/
namespace KiwiLean.P25b.Surgery
open Event
set_option autoImplicit false

def Under (k : ℕ) (w : List Event) := ∀ j, reset j ∈ w → j ≤ k

def Safe (T k : ℕ) (w : List Event) := Limited T k w ∧ Under k w

def Cheaper (k : ℕ) (u w : List Event) :=
  (∀ i, i ≤ k → count i u ≤ count i w) ∧ (Under k w → Under k u)

variable {T k i : ℕ} {u w : List Event}

theorem Cheaper.refl (k : ℕ) (u : List Event) : Cheaper k u u :=
  ⟨fun _ _ => le_rfl,id⟩

theorem Cheaper.transfer (h : Cheaper k u w) (s : Safe T k w) : Safe T k u :=
  ⟨fun j le => (h.1 j le).trans (s.1 j le),h.2 s.2⟩

theorem Cheaper.cons (h : Cheaper k u w) (e : Event) : Cheaper k (e::u) (e::w) := by
  constructor
  · intro j le
    cases e with
    | node => exact Nat.add_le_add_right (h.1 _ le) _
    | reset i => by_cases ji : i < j <;> simp [count,ji,h.1 _ le]
  intro old j mem
  rcases List.mem_cons.mp mem with eq|m
  · exact old j (List.mem_cons.mpr (.inl eq))
  exact h.2 (fun a ha => old a (List.mem_cons_of_mem _ ha)) j m

theorem Cheaper.pushVisit (h : Cheaper k u w) (i : ℕ) (b : Bool) :
    Cheaper k (visit i b u) (visit i b w) := by
  cases b
  · exact h.cons _
  exact (h.cons _).cons _

theorem Cheaper.drop (k i : ℕ) (u : List Event) : Cheaper k u (visit i false u) :=
  ⟨fun _ _ => Nat.le_add_right ..,fun h j mem => h j (List.mem_cons_of_mem _ mem)⟩

theorem Cheaper.high (le : k ≤ i) (u : List Event) : Cheaper k (visit i false u) u := by
  refine ⟨fun j h => ?_,?_⟩
  · simp [visit,count,not_lt.mpr (h.trans le)]
  intro h j m
  exact h j (by simpa [visit] using m)

theorem Cheaper.head (k : ℕ) (u : List Event) : Cheaper k (visit k true u) u := by
  refine ⟨fun j h => ?_,?_⟩
  · simp [visit,count,not_lt.mpr h]
  intro h j m
  simp [visit] at m
  exact m.elim (fun eq => eq.le) (h j)

theorem Cheaper.skip_head (k : ℕ) (u : List Event) : Cheaper k u (visit k true u) := by
  refine ⟨fun j h => ?_,?_⟩
  · simp [visit,count,not_lt.mpr h]
  intro h j m
  exact h j (by simp [visit,m])

theorem Safe.advance (s : Safe T k w) (stop : Stopped k T w) : Safe T (k+1) w :=
  ⟨s.1.next stop,fun j h => (s.2 j h).trans (Nat.le_succ k)⟩

namespace Picture
universe u
variable {α : Type u} {P : Base α} {Q : Finset (Products P)}
    {N : ℕ} {ops : Finset (Normalize.Branch (Colours P))}
    {t : Picture Q N} {b : Bool}

theorem Every.shift (h : Every (Safe T k) t b w) (e : Cheaper k u w) :
    Every (Safe T k) t b u := by
  induction t generalizing b w u with
  | tip => exact (e.pushVisit ..).transfer h
  | pass a _ _ ih => exact ⟨(e.pushVisit ..).transfer h.1,ih h.2 (e.pushVisit ..)⟩
  | gate a _ _ ih =>
    have l := e.pushVisit a.level b
    have r := l.pushVisit a.level false
    exact ⟨l.transfer h.1,r.transfer h.2.1,ih h.2.2 r⟩
  | fork a _ _ _ l r =>
    have p := e.pushVisit a.level b
    exact ⟨p.transfer h.1,l h.2.1 p,r h.2.2 p⟩

theorem Every.start (h : Every (Safe T k) t b w) (eq : t.top.level.val = k) (c : Bool) :
    Every (Safe T k) t c w := by
  have move : Cheaper k (visit t.top.level c w) (visit t.top.level b w) := by
    rw [eq]
    cases c <;> cases b
    · exact .refl ..
    · exact ⟨fun i le => (Cheaper.high le_rfl w).1 _ le |>.trans
        ((Cheaper.skip_head k w).1 _ le),fun h => (Cheaper.high le_rfl w).2 ((Cheaper.skip_head k w).2 h)⟩
    · exact ⟨fun i le => (Cheaper.head k w).1 _ le |>.trans ((Cheaper.drop k k w).1 _ le),
        fun h => (Cheaper.head k w).2 ((Cheaper.drop k k w).2 h)⟩
    exact .refl ..
  cases t with
  | tip => exact move.transfer h
  | pass => exact ⟨move.transfer h.1,h.2.shift move⟩
  | gate a _ _ =>
    have m := move.pushVisit a.level false
    exact ⟨move.transfer h.1,m.transfer h.2.1,h.2.2.shift m⟩
  | fork => exact ⟨move.transfer h.1,h.2.1.shift move,h.2.2.shift move⟩

theorem Every.gates [DecidableEq α] (h : Every (Safe T k) t b w)
    (v : Live ops t) : AllNodes (GateLE k) t := by
  induction v generalizing b w with
  | tip => exact trivial
  | pass _ _ _ ih => exact ⟨trivial,ih h.2⟩
  | gate _ eq _ _ ih =>
    refine ⟨?_,ih h.2.2⟩
    change _ ≤ k
    rw [eq]
    exact h.2.2.here.2 _ (by simp [visit])
  | fork _ _ _ _ _ l r => exact ⟨trivial,l h.2.1,r h.2.2⟩

#print axioms Every.gates
end Picture
end KiwiLean.P25b.Surgery
