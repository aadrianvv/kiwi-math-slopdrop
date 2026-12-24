import KiwiLean.R412.SectorForest

/-!
# R412: the forgotten branches of a star

Outside the chosen long edge, the interval cut is exactly
constant at its local end. The opposite end is isolated after
deletion, so every path to another attachment stays on the
near side.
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

theorem left_of_other (he : e ∉ S) (hx : P.tag (H.src e) = c)
    (hf : P.atNode c f) (hn : f ≠ e) :
    H.leftOf (P.star c) e (H.src f) := by
  have hm := P.mem_star.mpr (show P.atNode c e from .inl hx)
  have hu := P.apart hm (show P.atNode (P.tag (H.dst e)) e from .inr rfl)
    (fun h => P.outside e he (hx.trans h.symm))
  let Q : V → Prop := fun v => H.leftOf (P.star c) e v ∨ v = H.dst e
  have hh : Q (H.src f) := by
    refine ((P.corners hm (P.mem_star.mpr hf)) Q ?_).mp (.inl left_of_src)
    intro k hk
    by_cases h : k = e
    · subst k
      exact iff_of_true (.inl left_of_src) (.inr rfl)
    have ht := hu k (mem_erase.mpr ⟨h,hk⟩)
    simp only [Q,ht.1,ht.2,or_false,left_other hk h]
  exact hh.resolve_right (hu f (mem_erase.mpr ⟨hn,P.mem_star.mpr hf⟩)).1

theorem right_of_other (he : e ∉ S) (hx : P.tag (H.dst e) = c)
    (hf : P.atNode c f) (hn : f ≠ e) :
    ¬H.leftOf (P.star c) e (H.src f) := by
  have hm := P.mem_star.mpr (show P.atNode c e from .inr hx)
  have hu := P.apart hm (show P.atNode (P.tag (H.src e)) e from .inl rfl)
    (fun h => P.outside e he (h.trans hx.symm))
  intro hh
  have hp := hh (fun v => v = H.src e) (fun k hk =>
    iff_of_false (hu k hk).1 (hu k hk).2)
  exact (hu f (mem_erase.mpr ⟨hn,P.mem_star.mpr hf⟩)).1 (hp.mp rfl)

theorem rod_left {w : E → ℝ} (he : e ∉ S) (hx : P.tag (H.src e) = c)
    (hf : P.atNode c f) (hn : f ≠ e) :
    H.rod (P.star c) w e f t = 0 := by
  rw [rod,ite_eq_right hn,pinValue,ite_eq_left (P.left_of_other he hx hf hn)]

theorem rod_right {w : E → ℝ} (he : e ∉ S) (hx : P.tag (H.dst e) = c)
    (hf : P.atNode c f) (hn : f ≠ e) :
    H.rod (P.star c) w e f t = w e := by
  rw [rod,ite_eq_right hn,pinValue,ite_eq_right (P.right_of_other he hx hf hn)]

end Sectors
end Diagram
end KiwiLean.R412.Routing
