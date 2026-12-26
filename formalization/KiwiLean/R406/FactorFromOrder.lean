import KiwiLean.R406.FactorAlternatives
import KiwiLean.R406.ScalingTheorem
import KiwiLean.R406.PentagonUnique

/-! Classification in the open gap assuming only the growth bound, with no scaling or symmetry hypotheses. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

open Scaling

theorem exceptional_of_order {g : ℂ → ℂ} {a : ℝ} (p : OpenGap a)
    (entire : Differentiable ℂ g)
    (axis : ∀ z, g z = 0 → ∃ t : ℝ, 0 ≤ t ∧ z = t)
    (many : Set.Infinite {z | g z = 0})
    (pair : ∀ z, g z = 1 → ∃ t : ℝ, 0 ≤ t ∧ (z = rot a*t ∨ z = rot (-a)*t))
    (ones : Set.Infinite {z | g z = 1})
    (o : OrderAtMost g (sectorOrder a)) :
    a = α ∧ PositivePentagon g := by
  have R : RayData a g :=
    ⟨⟨entire,axis,many,shifted_product o p.order_pos p.order_lt entire axis many⟩,o,ones,pair⟩
  obtain ⟨eq,P⟩ := R.exceptional p (fun u v => real_indicators p u v)
    (fun κ => by intro _ _ u v; exact complex_indicators (κ:=κ) p u v)
  refine ⟨eq,entire,P,?_,many,(o.below p.order_pos p.order_lt).minimal entire.continuous P.nonzero⟩
  intro z hz
  obtain ⟨r,rp,e⟩ := axis z hz
  refine ⟨r,rp.lt_of_ne (fun h => ?_),e⟩
  rw [←h,ofReal_zero] at e
  exact P.nonzero (e ▸ hz)

#print axioms exceptional_of_order
end KiwiLean.R406
