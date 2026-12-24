import KiwiLean.P5e.SpectralSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-! Normalized sphere mean inequalities imply the corresponding
Lebesgue ball inequalities by disintegration in radius. No regularity
of the test is needed in the sign transfer itself. -/
namespace KiwiLean.P5e.Cone.Caps
open MeasureTheory Metric Set
open scoped ENNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

theorem angle_sign {f : Surface E → ℝ} (h : 0 ≤ ∫ u, f u ∂angle E) :
    0 ≤ ∫ u, f u ∂(volume : Measure E).toSphere := by
  have hp : 0 < (((volume : Measure E).toSphere univ)⁻¹).toReal :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
      (ENNReal.inv_ne_top.mpr (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)))
  rw [angle,integral_smul_measure,smul_eq_mul] at h
  exact nonneg_of_mul_nonneg_right h hp

theorem radial_sign {g : E → ℝ}
    (h : ∀ r : ℝ, 0 < r → 0 ≤ ∫ u : Surface E, g (r • u.val) ∂angle E) :
    0 ≤ ∫ z, g z := by
  let G := fun z : Surface E × Ioi (0:ℝ) ↦ g (z.2.val • z.1.val)
  let μ := (volume : Measure E)
  let ν := μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))
  have he : (∫ z, g z ∂μ) = ∫ z, G z ∂ν := by
    have hh := μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
      (Homeomorph.measurableEmbedding _) (fun z ↦ g ((homeomorphUnitSphereProd E).symm z).val)
    simpa only [Homeomorph.symm_apply_apply,homeomorphUnitSphereProd_symm_apply_coe,
      integral_subtype_comap (measurableSet_singleton (0:E)).compl g,
      restrict_compl_singleton,G,ν] using hh
  change 0 ≤ ∫ z, g z ∂μ
  rw [he]
  by_cases hi : Integrable G ν
  · unfold ν at hi ⊢
    rw [integral_prod_symm _ hi]
    exact integral_nonneg (fun r ↦ angle_sign (h r r.property))
  rw [integral_undef hi]

theorem ball_sign {g : E → ℝ} {z : E} {r : ℝ}
    (h : ∀ s : ℝ, 0 < s → s ≤ r → 0 ≤ ∫ u : Surface E, g (z+s • u.val) ∂angle E) :
    0 ≤ ∫ x in ball z r, g x := by
  rw [← integral_indicator measurableSet_ball,← integral_add_left_eq_self ((ball z r).indicator g) z]
  apply radial_sign
  intro s hs
  have he (u : Surface E) : z+s • u.val ∈ ball z r ↔ s < r := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs.le,
      mem_sphere_zero_iff_norm.mp u.property,mul_one]
  by_cases hh : s < r
  · simp only [Set.indicator,he,ite_eq_left hh]
    exact h s hs hh.le
  simp only [Set.indicator,he,ite_eq_right hh,integral_zero,le_refl]

theorem ball_submean {f : E → ℝ} {z : E} {r : ℝ}
    (hi : IntegrableOn f (ball z r))
    (hj : ∀ s : ℝ, 0 < s → s ≤ r →
      Integrable (fun u : Surface E ↦ f (z+s • u.val)) (angle E))
    (h : ∀ s : ℝ, 0 < s → s ≤ r → f z ≤ ∫ u : Surface E, f (z+s • u.val) ∂angle E) :
    volume.real (ball z r) * f z ≤ ∫ x in ball z r, f x := by
  have he : 0 ≤ ∫ x in ball z r, f x - f z := by
    apply ball_sign
    intro s hs hs'
    rw [integral_sub (hj s hs hs') (integrable_const _),integral_const,
      probReal_univ,one_smul]
    exact sub_nonneg.mpr (h s hs hs')
  rw [integral_sub hi (integrableOn_const measure_ball_lt_top.ne),setIntegral_const,
    smul_eq_mul] at he
  exact sub_nonneg.mp he

theorem ball_mean {f : E → ℝ} {z : E} {r : ℝ}
    (hi : IntegrableOn f (ball z r))
    (hj : ∀ s : ℝ, 0 < s → s ≤ r →
      Integrable (fun u : Surface E ↦ f (z+s • u.val)) (angle E))
    (h : ∀ s : ℝ, 0 < s → s ≤ r → f z = ∫ u : Surface E, f (z+s • u.val) ∂angle E) :
    volume.real (ball z r) * f z = ∫ x in ball z r, f x := by
  refine le_antisymm (ball_submean hi hj (fun s hs hs' ↦ (h s hs hs').le)) ?_
  have he : 0 ≤ ∫ x in ball z r, f z - f x := by
    apply ball_sign
    intro s hs hs'
    rw [integral_sub (integrable_const _) (hj s hs hs'),integral_const,
      probReal_univ,one_smul]
    exact sub_nonneg.mpr (h s hs hs').ge
  rw [integral_sub (integrableOn_const measure_ball_lt_top.ne) hi,setIntegral_const,
    smul_eq_mul] at he
  exact sub_nonneg.mp he

#print axioms ball_submean
#print axioms ball_mean
end
end KiwiLean.P5e.Cone.Caps
