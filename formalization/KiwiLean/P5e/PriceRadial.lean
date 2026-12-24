import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! A standard Gaussian integral of a test with zero mean on every
centered sphere vanishes. No PDE or asymptotic cone theorem is used. -/
namespace KiwiLean.P5e.Cone.Mesh
open MeasureTheory ProbabilityTheory Set Metric WithLp Real
open scoped ENNReal NNReal
noncomputable section

theorem sphere_cancel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {g : E → ℝ}
    (h : ∀ r : ℝ, 0 < r →
      (∫ u : sphere (0:E) 1, g (r • (u:E)) ∂μ.toSphere) = 0) :
    (∫ z, g z ∂μ) = 0 := by
  let G := fun z : sphere (0:E) 1 × Ioi (0:ℝ) ↦ g (z.2.val • z.1.val)
  have he : (∫ z, g z ∂μ) =
      (∫ z, G z ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
    have hh := μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
      (Homeomorph.measurableEmbedding _) (fun z ↦ g ((homeomorphUnitSphereProd E).symm z).val)
    simpa only [Homeomorph.symm_apply_apply,homeomorphUnitSphereProd_symm_apply_coe,
      integral_subtype_comap (measurableSet_singleton (0:E)).compl g,
      restrict_compl_singleton,G] using hh
  rw [he]
  by_cases hi : Integrable G (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)))
  · rw [integral_prod_symm _ hi]
    apply integral_eq_zero_of_ae
    exact ae_of_all _ (fun r ↦ h r r.property)
  exact integral_undef hi

variable (ι : Type*) [Fintype ι]

def joint (x : ι → ℝ) := ∏ i, gaussianPDFReal 0 1 (x i)

theorem joint_density :
    Measure.pi (fun _ : ι ↦ gaussianReal 0 1) =
      (volume : Measure (ι → ℝ)).withDensity (fun x ↦ ENNReal.ofReal (joint ι x)) := by
  refine Measure.pi_eq (fun s _ ↦ ?_)
  rw [withDensity_apply']
  have hi : Integrable (joint ι) ((volume : Measure (ι → ℝ)).restrict (Set.pi univ s)) := by
    change Integrable (joint ι)
      ((Measure.pi (fun _ : ι ↦ (volume : Measure ℝ))).restrict (Set.pi univ s))
    rw [Measure.restrict_pi_pi]
    exact Integrable.fintype_prod (f := fun _ ↦ gaussianPDFReal 0 1)
      (fun _ ↦ (integrable_gaussianPDFReal 0 1).restrict)
  have hh (x : ι → ℝ) : 0 ≤ joint ι x := Finset.prod_nonneg fun _ _ ↦
    gaussianPDFReal_nonneg _ _ _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hh)]
  change ENNReal.ofReal (∫ x, ∏ i, gaussianPDFReal 0 1 (x i) ∂
      (Measure.pi (fun _ : ι ↦ (volume : Measure ℝ))).restrict (Set.pi univ s)) = _
  rw [Measure.restrict_pi_pi,integral_fintype_prod_eq_prod (fun _ ↦ gaussianPDFReal 0 1),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ integral_nonneg (gaussianPDFReal_nonneg 0 1))]
  simp only [gaussianReal_apply_eq_integral 0 (one_ne_zero : (1:ℝ≥0) ≠ 0)]

def radial (r : ℝ) := (√(2*π))⁻¹ ^ Fintype.card ι * Real.exp (-r^2/2)

theorem joint_radial (x : ι → ℝ) :
    joint ι x = radial ι ‖toLp 2 x‖ := by
  simp only [joint,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,← Real.exp_sum,
    radial,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,
    ← Finset.sum_div,Finset.sum_neg_distrib]

theorem gaussian_sphere [Nonempty ι] {g : EuclideanSpace ℝ ι → ℝ} (hg : Measurable g)
    (h : ∀ r : ℝ, 0 < r → (∫ u : sphere (0 : EuclideanSpace ℝ ι) 1,
      g (r • u.val) ∂(volume : Measure (EuclideanSpace ℝ ι)).toSphere) = 0) :
    (∫ z, g z ∂stdGaussian (EuclideanSpace ℝ ι)) = 0 := by
  let F := fun z : EuclideanSpace ℝ ι ↦ radial ι ‖z‖ * g z
  have he : (∫ z, F z) = 0 := by
    refine sphere_cancel (fun r hr ↦ ?_)
    have hu (u : sphere (0 : EuclideanSpace ℝ ι) 1) :
        F (r • u.val) = radial ι r * g (r • u.val) := by
      unfold F
      rw [norm_smul,Real.norm_of_nonneg hr.le,mem_sphere_zero_iff_norm.mp u.property,mul_one]
    simp_rw [hu,integral_const_mul,h r hr,mul_zero]
  have hm : Measurable (fun x : ι → ℝ ↦ ENNReal.ofReal (joint ι x)) := by
    unfold joint
    fun_prop
  rw [← map_pi_eq_stdGaussian,integral_map
    (PiLp.volume_preserving_toLp ι).measurable.aemeasurable hg.aestronglyMeasurable,
    joint_density,integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  rw [← (PiLp.volume_preserving_toLp ι).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding] at he
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x ↦ ?_)) he
  change (ENNReal.ofReal (joint ι x)).toReal • g (toLp 2 x) = radial ι ‖toLp 2 x‖ * g (toLp 2 x)
  rw [ENNReal.toReal_ofReal (show 0 ≤ joint ι x from Finset.prod_nonneg
    (fun _ _ ↦ gaussianPDFReal_nonneg _ _ _)),smul_eq_mul,joint_radial]

#print axioms gaussian_sphere
end
end KiwiLean.P5e.Cone.Mesh
