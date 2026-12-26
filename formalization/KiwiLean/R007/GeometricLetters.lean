import KiwiLean.R007.GeometricRow
import KiwiLean.R033.CltGroup
/-! Genuine single geometric letters and their variance-matched Gaussians.
The centered law is a pushforward of the original integer count. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Filter Real

def letterLaw (p:unitInterval) (w:ℝ):Measure ℝ:=
  (geometricMeasure p).map (fun n=>w*centeredGeo p n)
instance (p:unitInterval) (w:ℝ):IsProbabilityMeasure (letterLaw p w):=by
  unfold letterLaw;infer_instance
def letterVariance (p:unitInterval) (w:ℝ):NNReal :=⟨w^2*geoVar p,mul_nonneg (sq_nonneg _) (geoVar_nonneg p)⟩

theorem letter_moments (p:unitInterval) (hp:p≠0) (w:ℝ):
    let ν:=letterLaw p w
    Integrable (fun z:ℝ=>z) ν ∧ Integrable (fun z:ℝ=>z^2) ν ∧
    Integrable (fun z:ℝ=>|z|^3) ν ∧ (∫z,z ∂ν)=0 ∧
    (∫z,z^2 ∂ν)=(letterVariance p w:ℝ) ∧ (∫z,|z|^3 ∂ν)≤|w|^3*(7/(p:ℝ)^3) := by
  intro ν
  let f(n:ℕ):ℝ:=w*centeredGeo p n
  have F:Measurable f:=measurable_of_countable _
  change Integrable _ ((geometricMeasure p).map f) ∧ _
  have i1:Integrable (fun z:ℝ=>z) ν:=(integrable_map_measure measurable_id.aestronglyMeasurable F.aemeasurable).mpr
    ((centeredGeo_integ p hp).const_mul w)
  have i2:Integrable (fun z:ℝ=>z^2) ν:=by
    apply (integrable_map_measure (by fun_prop) F.aemeasurable).mpr
    simpa only [Function.comp_def,f,mul_pow] using (centeredGeo_square_integ p hp).const_mul (w^2)
  have i3:Integrable (fun z:ℝ=>|z|^3) ν:=by
    apply (integrable_map_measure (by fun_prop) F.aemeasurable).mpr
    simpa only [Function.comp_def,f,abs_mul,mul_pow] using (centeredGeo_cube_integ p hp).const_mul (|w|^3)
  refine ⟨i1,i2,i3,?_,?_,?_⟩
  · change (∫z,z ∂((geometricMeasure p).map f))=0
    rw [integral_map F.aemeasurable (show AEStronglyMeasurable (fun z:ℝ=>z) ((geometricMeasure p).map f) by fun_prop)]
    change (∫z,w*centeredGeo p z ∂geometricMeasure p)=0
    rw [integral_const_mul,centeredGeo_zero p hp,mul_zero]
  · change (∫z,z^2 ∂((geometricMeasure p).map f))=w^2*geoVar p
    rw [integral_map F.aemeasurable (by fun_prop)]
    simp only [f,mul_pow,integral_const_mul]
    rw [show (∫z,centeredGeo p z^2 ∂geometricMeasure p)=geoVar p from geom_centered_variance p hp]
  · change (∫z,|z|^3 ∂((geometricMeasure p).map f))≤_
    rw [integral_map F.aemeasurable (by fun_prop)]
    simp only [f,abs_mul,mul_pow,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (centeredGeo_absolute_third p hp) (by positivity)

theorem normal_letter_moments (v:NNReal):
    let ν:=gaussianReal 0 v
    Integrable (fun z:ℝ=>z) ν ∧ Integrable (fun z:ℝ=>z^2) ν ∧
    Integrable (fun z:ℝ=>|z|^3) ν ∧ (∫z,z ∂ν)=0 ∧ (∫z,z^2 ∂ν)=(v:ℝ) := by
  intro ν
  have h2:MemLp (fun z:ℝ=>z) 2 ν:=memLp_id_gaussianReal' 2 (by norm_num)
  have h3:MemLp (fun z:ℝ=>z) (3:ℕ) ν:=memLp_id_gaussianReal' 3 (by norm_num)
  have e:(∫z,z ∂ν)=0:=integral_id_gaussianReal
  refine ⟨h2.integrable (by norm_num),h2.integrable_sq,?_,e,?_⟩
  · simpa only [Real.norm_eq_abs] using h3.integrable_norm_pow'
  · rw [←variance_of_integral_eq_zero h2.aemeasurable e]
    exact variance_fun_id_gaussianReal

/-- Uniform cubic price for the Gaussian with the same standard deviation,
even for extremely small geometric success probabilities. -/
theorem normal_letter_price (v:NNReal):
    (∫z,|z|^3 ∂gaussianReal 0 v)=(√(v:ℝ))^3*(∫z,|z|^3 ∂gaussianReal 0 1) := by
  let s:=√(v:ℝ)
  have D:(gaussianReal 0 1).map (fun z:ℝ=>s*z)=gaussianReal 0 v:=by
    rw [gaussianReal_map_const_mul,mul_zero]
    congr 1
    apply NNReal.coe_injective
    simp [s]
  rw [←D,integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_mul,abs_of_nonneg (Real.sqrt_nonneg (v:ℝ)),mul_pow,integral_const_mul,s]

#print axioms letter_moments
#print axioms normal_letter_price
end KiwiLean.R007.BlockFourier
