import KiwiLean.S0002.UniformRelative
import KiwiLean.S0002.RadialPullback
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! Relative comparison of physical lengths along the same round-speed
paths as the radial shape varies along a smooth affine interpolation. -/
namespace KiwiLean.S0002.GirthContinuity
open Real Set Filter MeasureTheory NormedSpace Pullback Metric
open scoped Topology ContDiff InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def blend (F G : E → ℝ) (s : ℝ) (x : E) := (1-s)*F x+s*G x

omit [FiniteDimensional ℝ E] in
theorem blend_smooth (F G : E → ℝ) (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (s : ℝ) :
  ContDiff ℝ 1 (blend F G s) := (contDiff_const.mul hF).add (contDiff_const.mul hG)

def blendDerivative (F G : E → ℝ) (s : ℝ) (u z : E) := (1-s)*fderiv ℝ F u z+s*fderiv ℝ G u z

omit [FiniteDimensional ℝ E] in
theorem blend_deriv (F G : E → ℝ) (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) (s : ℝ) (u z : E) :
    fderiv ℝ (blend F G s) u z=blendDerivative F G s u z := by
  have d := (((hF u).hasFDerivAt.const_mul (1-s)).add ((hG u).hasFDerivAt.const_mul s)).fderiv
  change (fderiv ℝ (blend F G s) u) z=_
  unfold blend
  change (fderiv ℝ ((fun y ↦ (1-s)*F y)+(fun y ↦ s*G y)) u) z=_
  rw [d]; rfl

def density (F G : E → ℝ) (ε : ℝ) (p : ℝ × (E × E)) :=
    unitSpeedFactor (blend F G p.1) p.2.1 p.2.2 (blendDerivative F G p.1 p.2.1 p.2.2) ε

omit [FiniteDimensional ℝ E] in
theorem density_pos (F G : E → ℝ) (ε : ℝ) (p : ℝ × (E × E)) : 0 < density F G ε p := by
  unfold density unitSpeedFactor denominator
  positivity

omit [FiniteDimensional ℝ E] in
theorem density_continuous (F G : E → ℝ) (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (ε : ℝ) :
    Continuous (density F G ε) := by
  have f' : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  have g' : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by simp)
  have d : Continuous (fun p : ℝ × (E × E) ↦ blendDerivative F G p.1 p.2.1 p.2.2) := by
    unfold blendDerivative
    fun_prop
  have den : Continuous (fun p : ℝ × (E × E) ↦ denominator (blendDerivative F G p.1 p.2.1 p.2.2) ε) := by
    unfold denominator; fun_prop
  have dn (p : ℝ × (E × E)) : denominator (blendDerivative F G p.1 p.2.1 p.2.2) ε ≠ 0 := by
    unfold denominator; positivity
  have sh : Continuous (fun p : ℝ × (E × E) ↦ shiftedDirection p.2.1 p.2.2 (blendDerivative F G p.1 p.2.1 p.2.2) ε) := by
    unfold shiftedDirection
    exact (den.inv₀ dn).smul (by fun_prop)
  have cf := hF.continuous
  have cg := hG.continuous
  unfold density unitSpeedFactor blend
  fun_prop

def tangentData (c : RoundSpeedLoop E) (t : ℝ) : E × E :=
  (c.curve t,normalize (deriv c.curve t))

omit [FiniteDimensional ℝ E] in
theorem tangent_ae (c : RoundSpeedLoop E) : ∀ᵐ t ∂volume.restrict (Ioc 0 (2*π)),
    tangentData c t ∈ sphere (0:E) 1 ×ˢ sphere (0:E) 1 := by
  filter_upwards [c.speed_ae] with t ht
  have hn : deriv c.curve t ≠ 0 := by intro h; rw [h,norm_zero] at ht; exact c.pos.ne ht
  exact ⟨by simpa [tangentData,mem_sphere,dist_zero_right] using c.unit t,
    by simpa [tangentData,mem_sphere,dist_zero_right] using norm_normalize hn⟩


private theorem tangent_meas (c : RoundSpeedLoop E) :
    AEStronglyMeasurable (tangentData c) (volume.restrict (Ioc 0 (2*π))) := by
  have co : ContinuousOn c.curve (Ioc 0 (2*π)) := c.ac.continuousOn.mono (by
    rw [uIcc_of_le (by positivity : 0 ≤ 2*π)]; exact Ioc_subset_Icc_self)
  have cm := co.aestronglyMeasurable (μ:=volume) measurableSet_Ioc
  have dd : StronglyMeasurable (deriv c.curve) := stronglyMeasurable_deriv c.curve
  have dm : StronglyMeasurable (fun t ↦ normalize (deriv c.curve t)) := by
    unfold NormedSpace.normalize; borelize E; exact (dd.norm.measurable.inv.smul dd.measurable).stronglyMeasurable
  exact cm.prodMk dm.aestronglyMeasurable

private theorem density_integrable (F G : E → ℝ) (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (ε s : ℝ) (c : RoundSpeedLoop E) :
    Integrable (fun t ↦ density F G ε (s,tangentData c t)) (volume.restrict (Ioc 0 (2*π))) := by
  let K := sphere (0:E) 1 ×ˢ sphere (0:E) 1
  have hc : IsCompact K := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  let D := fun x : E × E ↦ density F G ε (s,x)
  have cd : Continuous D := (density_continuous F G hF hG ε).comp (continuous_const.prodMk continuous_id)
  obtain ⟨B,hB⟩ := hc.bddAbove_image cd.continuousOn
  apply (integrable_const B).mono' (cd.comp_aestronglyMeasurable (tangent_meas c))
  filter_upwards [tangent_ae c] with t ht
  rw [Real.norm_eq_abs,abs_of_pos (density_pos F G ε _)]
  exact hB ⟨tangentData c t,ht,rfl⟩

omit [FiniteDimensional ℝ E] in
private theorem actual_length (F G : E → ℝ) (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (ε s : ℝ) (c : RoundSpeedLoop E) :
    inducedLength (blend F G s) ε c=c.speed*∫ t in (0:ℝ)..2*π,density F G ε (s,tangentData c t) := by
  rw [inducedLength_eq _ ((blend_smooth F G hF hG s).differentiable (by decide))]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  unfold density tangentData
  dsimp only
  rw [blend_deriv F G (hF.differentiable (by decide)) (hG.differentiable (by decide))]

/-- Uniform two-sided comparison holds for every round-speed loop, with
no bound on the length or on the number of segments. -/
theorem length_relative (F G : E → ℝ) (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (ε s e : ℝ) (he : 0<e) : ∀ᶠ t in 𝓝 s, ∀ c : RoundSpeedLoop E,
    (1-e)*inducedLength (blend F G s) ε c ≤ inducedLength (blend F G t) ε c ∧
    inducedLength (blend F G t) ε c ≤ (1+e)*inducedLength (blend F G s) ε c := by
  let K := sphere (0:E) 1 ×ˢ sphere (0:E) 1
  have H := uniform_relative (density F G ε) K ((isCompact_sphere _ _).prod (isCompact_sphere _ _))
    (density_continuous F G hF hG ε) s (fun x _ => density_pos F G ε _) e he
  filter_upwards [H] with t ht
  intro c
  have intS := density_integrable F G hF hG ε s c
  have intT := density_integrable F G hF hG ε t c
  rw [actual_length F G hF hG ε s c,actual_length F G hF hG ε t c]
  simp only [intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π)]
  have l : ∀ᵐ x ∂volume.restrict (Ioc 0 (2*π)),
      (1-e)*density F G ε (s,tangentData c x) ≤ density F G ε (t,tangentData c x) := by
    filter_upwards [tangent_ae c] with x hx; exact (ht _ hx).1
  have u : ∀ᵐ x ∂volume.restrict (Ioc 0 (2*π)),
      density F G ε (t,tangentData c x) ≤ (1+e)*density F G ε (s,tangentData c x) := by
    filter_upwards [tangent_ae c] with x hx; exact (ht _ hx).2
  have L := integral_mono_ae (intS.const_mul (1-e)) intT l
  have U := integral_mono_ae intT (intS.const_mul (1+e)) u
  rw [integral_const_mul] at L U
  constructor
  · calc _ = c.speed*((1-e)*(∫ x in Ioc 0 (2*π),density F G ε (s,tangentData c x))) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left L c.pos.le
  · calc _ ≤ c.speed*((1+e)*(∫ x in Ioc 0 (2*π),density F G ε (s,tangentData c x))) := mul_le_mul_of_nonneg_left U c.pos.le
         _ = _ := by ring

/-- Continuity of the unrestricted infimum of physical integral lengths. -/
theorem continuous_blended_infimum [Nonempty (RoundSpeedLoop E)] (F G : E → ℝ)
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (ε : ℝ) :
    Continuous (fun s : ℝ ↦ value (inducedLength (blend F G s) ε)) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  apply continuousAt_value
  · intro t c
    rw [actual_length F G hF hG ε t c,intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π)]
    exact mul_nonneg c.pos.le (integral_nonneg (fun _ => (density_pos F G ε _).le))
  · intro e he; exact length_relative F G hF hG ε s e he

end
end KiwiLean.S0002.GirthContinuity
