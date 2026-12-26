import KiwiLean.S0009.LowerCost
import KiwiLean.S0009.UpperCost
import KiwiLean.S0009.Convergent

/-! The full favourite-site upper-function test on the canonical
increment space. Both comparisons hold simultaneously for all
choices of favourite at the times in question. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

namespace Simple
variable {μ : Measure Path} [IsProbabilityMeasure μ] (S : Simple μ)
include S

theorem costs : ∃ L U c : ℝ, Costs μ L U c := by
  obtain ⟨B,h⟩ := eventually_atTop.1 (Tilt.lower_cost S)
  refine ⟨max 131072 B,Tilt.upperConstant,Tilt.lowerConstant,?_,Tilt.upperConstant_pos,
    Tilt.lowerConstant_pos,?_,?_⟩
  · exact le_max_of_le_left (by norm_num)
  · intro m n x p q
    exact Tilt.upper_cost S m n (by linarith [le_max_left (131072:ℝ) B]) q
  intro n x p q
  have K : 0 ≤ x := by linarith [le_max_left (131072:ℝ) B]
  exact h x ((le_max_right _ _).trans p) n (by linarith)

theorem favourite_site_test {a : ℕ → ℝ} (h : Monotone a) (p : ∀ i, 0 < a i) :
    (Summable (term a) → ∀ᵐ w ∂μ, ∀ᶠ n in atTop,
      ∀ z, Favourite w n z → (z:ℝ) < a n * √n) ∧
    (¬ Summable (term a) → ∀ᵐ w ∂μ, ∃ᶠ n in atTop,
      ∀ z, Favourite w n z → a n * √n < z) := by
  obtain ⟨_,_,_,C⟩ := S.costs
  exact ⟨C.convergent h p,C.divergent S.independent S.gaussian_cost h p⟩

end Simple
end KiwiLean.S0009
