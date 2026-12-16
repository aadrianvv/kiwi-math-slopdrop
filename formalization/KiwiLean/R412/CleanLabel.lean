import KiwiLean.R412.ForestDensity

/-!
# R412: support-restricted jumps at actual observed size

Use the nonwrapping test on both selected nets. Quotient distance
controls a fixed edge's profiles on this one label, whether or
not the edge occurs in a minimizing route. This is the comparison
for common stars used in (13), not a global Lipschitz assertion.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump.Charts

variable {X I E : Type*} [Fintype X] [DecidableEq X]
  {M N m : ℕ} {Q : Charts X E} {C : Clock X I M N m}
  {W : History X M} {D : PseudoMetricSpace X} {x y : X} {i : I} {j : ℕ}

theorem clean_jump (H : C.Input) (HW : C.Complete W) (V : Q.Valid C)
    (hd : ∀ u v, pdist (C.delta W N) u v ≤ pdist D u v)
    (hi : ¬Q.wraps C i) (hx : x ∈ C.labels.points i) (hy : y ∈ C.labels.points i)
    (hj : j ≤ N) (e : E)
    (hs : ∀ a, x ∈ (Q.lane j e a).support ∧ y ∈ (Q.lane j e a).support) :
    pdist (Q.eta C j e) x y ≤ 2*Q.norm*(C.b*size D (C.labels.points i)) := by
  let d := size D (C.labels.points i)
  have he (a : Bool) : ((Q.lane j e a).net C.labels C.K).peak x y ≤ 2*Q.norm*(C.b*d) := by
    refine le_trans (Lane.peak_le_spread (P := Q.lane j e a) (A := C.labels) (i := i)
      (clipped_mem hx (hs a).1) (clipped_mem hy (hs a).2) C.K) ?_
    apply (V.lanes j hj e a).no_wrap H.hb (fun h => hi ⟨j,hj,e,a,h⟩)
      (zero_le_one.trans (one_le_size ..))
    intro l hl r hr
    exact ((C.level W j).controls (W.colors j) C.labels W.tower.fallback
      (Parameters.theta M C.b) C.threshold (C.s j) l r).2.1.trans
        ((HW.dominated hj l r).trans ((hd l r).trans (le_size _ hl hr)))
  exact max_le (he false) (he true)

end KiwiLean.R412.Bump.Charts
