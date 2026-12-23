import KiwiLean.S0006.InverseGram
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Topology.Instances.Matrix

/-! Joint Borel measurability and positivity of the inverse-Gram statistic,
including the totalized singular locus. -/
namespace KiwiLean.S0006
open MeasureTheory Matrix
open scoped Matrix BigOperators
variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem inverseGramQ_nonneg_all (w : ι → F) (h : ι → ℝ) : 0 ≤ inverseGramQ w h := by
  by_cases hw : LinearIndependent ℝ w
  · exact inverseGramQ_nonneg w hw h
  · have hs : ¬ IsUnit (Matrix.gram ℝ w).det := by
      simpa only [isUnit_iff_ne_zero,Matrix.det_gram_ne_zero_iff_linearIndependent] using hw
    simp [inverseGramQ,Matrix.nonsing_inv_apply_not_isUnit _ hs]

theorem measurable_inverseGramQ_joint [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] :
    Measurable (fun p : (ι→F) × (ι→ℝ) => inverseGramQ p.1 p.2) := by
  let G := fun w : ι→F => Matrix.gram ℝ w
  have hc : Continuous G := continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply i).inner (continuous_apply j)
  have hi : Measurable (fun w => (G w)⁻¹) := by
    simp only [Matrix.inv_def,Ring.inverse_eq_inv]
    exact hc.matrix_det.measurable.inv.smul hc.matrix_adjugate.measurable
  change Measurable (fun p : (ι→F)×(ι→ℝ) => ∑ i, p.2 i * ∑ j, (G p.1)⁻¹ i j*p.2 j)
  apply Finset.measurable_fun_sum
  intro i _
  apply ((measurable_pi_apply i).comp measurable_snd).mul
  apply Finset.measurable_fun_sum
  intro j _
  exact (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hi.comp measurable_fst))).mul
    ((measurable_pi_apply j).comp measurable_snd))

end KiwiLean.S0006
#print axioms KiwiLean.S0006.measurable_inverseGramQ_joint
