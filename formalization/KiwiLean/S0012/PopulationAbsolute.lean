import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A summably L¹ family is absolutely summable a.e. and its sum is
integrable. Keeping this fact generic prevents kernel expansion of the
tree's actual generation count within infinite sums. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

theorem absolute_population_budget {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : ℕ→X→ℝ)
    (hm : ∀ n,Measurable (f n)) (hi : ∀ n,Integrable (f n) μ)
    (hs : Summable (fun n=>∫ x,‖f n x‖ ∂μ)) :
    (∀ᵐ x ∂μ,Summable (fun n=>f n x)) ∧ Integrable (fun x=>∑' n,f n x) μ := by
  have E (n : ℕ) : ∫⁻ x, ‖f n x‖ₑ ∂μ=ENNReal.ofReal (∫ x,‖f n x‖ ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hi n).norm (ae_of_all _ (fun x=>norm_nonneg _))]
    simp only [ofReal_norm]
  have F : ∑' n,(∫⁻ x,‖f n x‖ₑ ∂μ) ≠ ∞ := by simp_rw [E];exact hs.tsum_ofReal_ne_top
  have G : ∑' n,eLpNorm (f n) 1 μ ≠ ∞ := by
    have H (n : ℕ) := eLpNorm_one_eq_lintegral_enorm (hi n).aestronglyMeasurable
    simp only [H];exact F
  refine ⟨(summable_norm_of_tsum_eLpNorm_ne_top (p:=(1:ℝ≥0∞)) le_rfl G).mono (fun x h=>h.of_norm),?_⟩
  refine ⟨(Measurable.tsum hm).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  apply lt_of_le_of_lt (lintegral_mono (fun x=>enorm_tsum_le_tsum_enorm (f:=fun n=>f n x)))
  rw [lintegral_tsum (fun n=>(hi n).aestronglyMeasurable.enorm)];exact F.lt_top

#print axioms absolute_population_budget
end
end KiwiLean.S0012
