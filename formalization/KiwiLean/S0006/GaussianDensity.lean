import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Pi
/-! Product density and radial Lebesgue density for the actual standard Gaussian
in Euclidean coordinates, proved by finite-dimensional Fubini. -/
namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory Set WithLp Real
open scoped ENNReal BigOperators
variable {I : Type*} [Fintype I]

theorem gaussian_pi_product_density :
    (Measure.pi (fun _ : I => gaussianReal 0 1)) =
      (volume : Measure (I → ℝ)).withDensity (fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change (∫⁻ x, ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))
    ∂(Measure.pi (fun _ : I => (volume : Measure ℝ))).restrict (univ.pi s)) = _
  rw [Measure.restrict_pi_pi]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod (f:=fun (_:I) => gaussianPDFReal 0 1)
      (fun i => (integrable_gaussianPDFReal 0 1).restrict (s:=s i)))
    (Filter.Eventually.of_forall fun x => Finset.prod_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _)),
    integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
  exact Finset.prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral 0 (by norm_num) (s i)).symm

noncomputable def gaussRadialDensity (m : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.sqrt (2*Real.pi))⁻¹ ^ m * Real.exp (-(r^2)/2))

lemma gaussRadialDensity_measurable (m : ℕ) : Measurable (gaussRadialDensity m) := by
  unfold gaussRadialDensity; fun_prop

lemma gaussianPDF_product_eq_radial (x : I → ℝ) :
    ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i)) =
      gaussRadialDensity (Fintype.card I) ‖toLp 2 x‖ := by
  unfold gaussRadialDensity
  congr 1
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, ← Real.exp_sum, EuclideanSpace.real_norm_sq_eq]
  rw [← Finset.sum_div,Finset.sum_neg_distrib]

theorem stdGaussian_euclidean_density :
    stdGaussian (EuclideanSpace ℝ I) =
      (volume : Measure (EuclideanSpace ℝ I)).withDensity
        (fun x => gaussRadialDensity (Fintype.card I) ‖x‖) := by
  rw [← map_pi_eq_stdGaussian,gaussian_pi_product_density]
  let e := (MeasurableEquiv.toLp 2 (I → ℝ))
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp I
  change Measure.map e _ = _
  ext s hs
  rw [Measure.map_apply he.measurable hs,withDensity_apply _ (he.measurable hs),
    withDensity_apply _ hs]
  simp_rw [gaussianPDF_product_eq_radial]
  have h := (he.restrict_preimage_emb e.measurableEmbedding s).lintegral_comp_emb e.measurableEmbedding
      (fun x : EuclideanSpace ℝ I => gaussRadialDensity (Fintype.card I) ‖x‖)
  exact h

end KiwiLean.S0006
#print axioms KiwiLean.S0006.stdGaussian_euclidean_density
