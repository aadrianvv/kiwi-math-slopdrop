import KiwiLean.R412.SectorPort
import KiwiLean.R412.TreePotential

/-!
# R412: the split-tree structure of a physical star

Index the cuts by any bijective roster of the incident edges.
Compatibility follows by propagating the complementary-quadrant
predicate: it is constant across either distinguished edge, and
all other edges keep both side bits.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y C : Type*} [MetricSpace Y]

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {e f k : E} {A S : Finset E}
  {u v : V} {s t : ℝ} {a b : Y}

namespace Sectors

variable [Fintype E] {c : C} (P : H.Sectors S C)

theorem quadrant (he : P.atNode c e) (hf : P.atNode c f) (hn : f ≠ e)
    (hu : P.corner c u) :
    P.opposite c e u = P.opposite c e (H.src f) ∨
      P.opposite c f u = P.opposite c f (H.src e) := by
  let Q (v : V) := P.opposite c e v = P.opposite c e (H.src f) ∨
    P.opposite c f v = P.opposite c f (H.src e)
  have hc : P.corner c (H.src e) := ⟨e,P.mem_star.mpr he,.inl rfl⟩
  apply (P.connected hc hu Q ?_).mp (.inr rfl)
  intro k hk
  by_cases h : k = e
  · subst k
    exact iff_of_true (.inr rfl) (.inr (P.other he hn.symm).symm)
  by_cases g : k = f
  · subst k
    exact iff_of_true (.inl rfl) (.inl (P.other hf hn).symm)
  unfold Q
  rw [P.other (P.mem_star.mp hk) h,P.other (P.mem_star.mp hk) g]

abbrev Nodes (c : C) := {v : V // P.corner c v}

variable {F : Type*}

structure Roster (P : H.Sectors S C) (c : C) (name : F → E) : Prop where
  active : ∀ i, P.atNode c (name i)
  one : Function.Injective name
  all : ∀ e, P.atNode c e → ∃ i, name i = e

namespace Roster

variable {P} {name : F → E} (N : P.Roster c name)
  (w : F → ℝ) (hw : ∀ i, 0 ≤ w i)

def src (i : F) : P.Nodes c :=
  ⟨H.src (name i),name i,P.mem_star.mpr (N.active i),.inl rfl⟩

def dst (i : F) : P.Nodes c :=
  ⟨H.dst (name i),name i,P.mem_star.mpr (N.active i),.inr rfl⟩

def side (name : F → E) (i : F) (v : P.Nodes c) := P.opposite c (name i) v.val

include N in
theorem compatible (i j : F) :
    ∃ a b, ∀ v : P.Nodes c, side name i v = a → side name j v ≠ b := by
  by_cases hij : j = i
  · subst j
    exact ⟨false,true,fun _ h => by rw [h]; decide⟩
  refine ⟨!(side name i (N.src j)),!(side name j (N.src i)),?_⟩
  intro v hv hv'
  rcases P.quadrant (N.active i) (N.active j) (fun h => hij (N.one h)) v.property with h|h
  · exact (Bool.not_eq_self _).mp (hv.symm.trans h)
  exact (Bool.not_eq_self _).mp (hv'.symm.trans h)

theorem connected (Q : P.Nodes c → Prop) (x y : P.Nodes c) (hx : Q x) (hy : ¬Q y) :
    ∃ i, Q (N.src i) ≠ Q (N.dst i) := by
  by_contra! h
  let R (v : V) := ∃ hv : P.corner c v, Q ⟨v,hv⟩
  have hr : H.Stable (P.star c) R := by
    intro e he
    obtain ⟨i,rfl⟩ := N.all e (P.mem_star.mp he)
    constructor
    · rintro ⟨_,hq⟩
      exact ⟨(N.dst i).property,(h i).mp hq⟩
    rintro ⟨_,hq⟩
    exact ⟨(N.src i).property,(h i).mpr hq⟩
  obtain ⟨_,hh⟩ := (P.connected x.property y.property R hr).mp ⟨x.property,hx⟩
  exact hy hh

def tree : SplitTree (P.Nodes c) F where
  side := side name
  u := N.src
  v := N.dst
  cost := w
  nn := hw
  start _ := P.start _
  finish i := P.finish (N.active i)
  other i _ h := P.other (N.active i) (fun hu => h (N.one hu.symm))
  compatible := N.compatible
  connected := N.connected

theorem foot (i : F) (v : P.Nodes c) :
    ((N.tree w hw).foot i v).val = P.foot c (name i) v.val := by
  change (if side name i v then N.dst i else N.src i).val = if side name i v then _ else _
  split <;> rfl

end Roster

end Sectors
end Diagram
end KiwiLean.R412.Routing
