import KiwiLean.P5e.SpectralExtend
import KiwiLean.P5e.SpectralLocal
import KiwiLean.P5e.ConeDual

namespace KiwiLean.P5e.Cone.Caps
open MeasureTheory Metric Set Real Mellin
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {K : Set E} {r : ℝ} {H : E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem from_scaled_ball {a t : ℝ} {x y : E} (ha : 0 < a)
    (hy : y ∈ closedBall (a • x) (a*t)) :
    a⁻¹ • y ∈ closedBall x t := by
  have he : a⁻¹ • (a • x) = x := by rw [smul_smul,inv_mul_cancel₀ ha.ne',one_smul]
  rw [← he,mem_closedBall,dist_smul₀,Real.norm_of_nonneg (by positivity)]
  exact (inv_mul_le_iff₀ ha).mpr hy

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem to_scaled_ball {a t : ℝ} {x y : E} (ha : 0 < a)
    (hy : y ∈ closedBall x t) : a • y ∈ closedBall (a • x) (a*t) := by
  rw [mem_closedBall,dist_smul₀,Real.norm_of_nonneg ha.le]
  exact mul_le_mul_of_nonneg_left hy ha.le

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem sample_in_ball (x : E) {t : ℝ} (ht : 0 < t) (u : Surface E) :
    x + t • u.val ∈ closedBall x t := by
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg ht.le,mem_sphere_zero_iff_norm.mp u.property,mul_one]

theorem BallMode.extend_spherical (h : BallMode K r H) (hk : Squash.Pointed K)
    (x : E) {t : ℝ} (ht : 0 < t) (hb : closedBall x t ⊆ Kᶜ) :
    (∫ u : Surface E, extendProfile H r (x+t • u.val) ∂angle E) = extendProfile H r x := by
  let s (u : Surface E) := x+t • u.val
  have hs : Continuous s := by unfold s; fun_prop
  let μ := (angle E).map s
  let _ : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure ((angle E).map s))
  have hμ : ∀ᵐ z ∂μ, z ∈ closedBall x t :=
    (ae_map_iff hs.measurable.aemeasurable measurableSet_closedBall).mpr
      (Filter.Eventually.of_forall (sample_in_ball x ht))
  have hc := extend_continuous h.ratio h.dyadic h.cont
  rw [← integral_map hs.measurable.aemeasurable hc.measurable.aestronglyMeasurable]
  apply extend_mean h.ratio h.dyadic μ (isCompact_closedBall x t) hμ x
  intro n hx hn
  let a := ((2:ℝ)^n)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hsub : closedBall (a • x) (a*t) ⊆ closedBall (0:E) 1 := by
    intro z hz
    have hu := from_scaled_ball ha hz
    have hv := hn _ hu
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),inv_inv] at hv
    rw [mem_closedBall,dist_zero_right]
    have hv' : a⁻¹ * ‖z‖ < (2:ℝ)^n := by simpa [a] using hv
    have hf := mul_lt_mul_of_pos_left hv' ha
    have ha' : a * (2:ℝ)^n = 1 := inv_mul_cancel₀ (by positivity)
    change a * (a⁻¹ * ‖z‖) < a * (2:ℝ)^n at hf
    rw [← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul,ha'] at hf
    exact hf.le
  have hout : closedBall (a • x) (a*t) ⊆ Kᶜ := by
    intro z hz hzK
    exact hb (from_scaled_ball ha hz) (hk.smul _ (by positivity) z hzK)
  change (∫ z, (H ∘ fun z : E ↦ a • z) z ∂(angle E).map s) = H (a • x)
  rw [integral_map hs.measurable.aemeasurable
    (h.meas.comp (by fun_prop : Measurable (fun z : E ↦ a • z))).aestronglyMeasurable]
  simp_rw [Function.comp_apply,s,smul_add,smul_smul]
  exact h.mean _ _ (mul_pos ha ht) hsub hout

omit [Nontrivial E] in
theorem BallMode.global_zero (h : BallMode K r H) (hk : Squash.Pointed K)
    {x : E} (hx : x ∈ K) : extendProfile H r x = 0 := by
  unfold extendProfile scaledProfile
  rw [h.zero _ (hk.smul _ (by positivity) _ hx),mul_zero]

omit [Nontrivial E] in
theorem BallMode.global_positive (h : BallMode K r H) (hk : Squash.Pointed K)
    {x : E} (hx : x ∉ K) : 0 < extendProfile H r x := by
  apply extend_pos h.ratio h.dyadic
  intro a ha hb
  refine h.pos _ hb (fun he ↦ hx ?_)
  simpa only [smul_smul,inv_mul_cancel₀ ha.ne',one_smul] using hk.smul a⁻¹ (by positivity) _ he

def coneProfile (H : E → ℝ) (r : ℝ) (x : E) : ℝ :=
  homogeneousAverage (extendProfile H r) (-log r / log 2) x

omit [Nontrivial E] in
theorem BallMode.profile_homogeneous (h : BallMode K r H)
    {u : ℝ} (hu : 0 < u) (x : E) :
    coneProfile H r (u • x) = u ^ (-log r / log 2) * coneProfile H r x := by
  unfold coneProfile
  apply homogeneousAverage_smul _ hu
  intro z
  rw [extend_dyadic h.ratio h.dyadic,div_mul_cancel₀ _ (log_ne_zero_of_pos_of_ne_one
    (by norm_num) (by norm_num)),exp_neg, exp_log h.ratio]

omit [Nontrivial E] in
theorem BallMode.profile_continuous (h : BallMode K r H) : Continuous (coneProfile H r) :=
  homogeneousAverage_continuous (extend_continuous h.ratio h.dyadic h.cont)

theorem BallMode.profile_spherical (h : BallMode K r H) (hk : Squash.Pointed K)
    (x : E) {t : ℝ} (ht : 0 < t) (hb : closedBall x t ⊆ Kᶜ) :
    (∫ u : Surface E, coneProfile H r (x+t • u.val) ∂angle E) = coneProfile H r x := by
  let s (u : Surface E) := x+t • u.val
  have hs : Continuous s := by unfold s; fun_prop
  let μ := (angle E).map s
  let _ : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure ((angle E).map s))
  have hμ : ∀ᵐ z ∂μ, z ∈ closedBall x t :=
    (ae_map_iff hs.measurable.aemeasurable measurableSet_closedBall).mpr
      (Filter.Eventually.of_forall (sample_in_ball x ht))
  have hc := extend_continuous h.ratio h.dyadic h.cont
  unfold coneProfile
  rw [← integral_map hs.measurable.aemeasurable
    (homogeneousAverage_continuous hc).measurable.aestronglyMeasurable]
  apply homogeneousAverage_mean hc μ (isCompact_closedBall x t) hμ x
  intro j _
  let a := exp j
  have ha : 0 < a := exp_pos _
  have hout : closedBall (a • x) (a*t) ⊆ Kᶜ := by
    intro z hz hzK
    exact hb (from_scaled_ball ha hz) (hk.smul _ (by positivity) z hzK)
  change (∫ z, (extendProfile H r ∘ fun z : E ↦ a • z) z ∂(angle E).map s) =
    extendProfile H r (a • x)
  rw [integral_map hs.measurable.aemeasurable
    (hc.measurable.comp (by fun_prop : Measurable (fun z : E ↦ a • z))).aestronglyMeasurable]
  simp_rw [Function.comp_apply,s,smul_add,smul_smul]
  exact h.extend_spherical hk _ (mul_pos ha ht) hout

omit [Nontrivial E] in
theorem BallMode.profile_zero (h : BallMode K r H) (hk : Squash.Pointed K)
    {x : E} (hx : x ∈ K) : coneProfile H r x = 0 := by
  unfold coneProfile homogeneousAverage profile
  simp_rw [fun t : ℝ ↦ h.global_zero hk (hk.smul (exp t) (exp_pos _).le x hx),mul_zero]
  exact intervalIntegral.integral_zero

omit [Nontrivial E] in
theorem BallMode.profile_positive (h : BallMode K r H) (hk : Squash.Pointed K)
    {x : E} (hx : x ∉ K) : 0 < coneProfile H r x := by
  apply homogeneousAverage_pos (extend_continuous h.ratio h.dyadic h.cont)
  intro a ha
  apply h.global_positive hk
  intro hax
  apply hx
  simpa only [smul_smul,inv_mul_cancel₀ ha.ne',one_smul] using hk.smul a⁻¹ (by positivity) _ hax

#print axioms BallMode.profile_homogeneous
#print axioms BallMode.profile_spherical
#print axioms BallMode.profile_zero
#print axioms BallMode.profile_positive
#print axioms BallMode.extend_spherical
#print axioms BallMode.global_zero
#print axioms BallMode.global_positive
end
end KiwiLean.P5e.Cone.Caps
