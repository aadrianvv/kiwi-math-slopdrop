import KiwiLean.S0012.SpineL2Identity
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! Literal finite depth average is linear on measurable tests. The
density change converts a Q-centered test to the exact GW-centered
weighted numerator required by the actual conditional iid estimate. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

theorem spine_real_add (w f g : Tree→ℝ) (n : ℕ) :
    spineAverageReal w (f+g) n=spineAverageReal w f n+spineAverageReal w g n := by
  funext T
  unfold spineAverageReal generationTestReal
  simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,add_div]

theorem spine_real_smul (w g : Tree→ℝ) (n : ℕ) (c : ℝ) :
    spineAverageReal w (c • g) n=c • spineAverageReal w g n := by
  funext T
  unfold spineAverageReal generationTestReal
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [←mul_div_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem spine_real_sub (w f g : Tree→ℝ) (n : ℕ) :
    spineAverageReal w (f-g) n=spineAverageReal w f n-spineAverageReal w g n := by
  funext T
  unfold spineAverageReal generationTestReal
  simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,sub_div]

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]
theorem spine_real_integral (w g : Tree→ℝ) (hw : Measurable w) (hWp : ∀ T,0≤w T) :
    (∫ T,g T ∂spineLaw ν (fun U=>ENNReal.ofReal (w U)))=∫ T,w T*g T ∂gw ν := by
  rw [spineLaw,integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (hWp _)]

#print axioms spine_real_add
#print axioms spine_real_smul
#print axioms spine_real_sub
#print axioms spine_real_integral
end
end KiwiLean.S0012
