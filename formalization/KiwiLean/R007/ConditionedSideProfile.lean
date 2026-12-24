import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Exact normalization of the size-conditioned Gaussian Durfee profile.

Here `v` is the variance clock of one wing and `b` is the limiting side
divided by the temperature. The two factors in `jointProfile` use the
same normalization as `sideDensity` and `conditionalPrice`. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open MeasureTheory Filter Real
open scoped Topology

def jointProfile (b v x : ℝ) : ℝ :=
  (exp (-2 * x ^ 2) / sqrt (π / 2)) *
    (((sqrt 2)⁻¹ * (sqrt (2 * π) * exp (-(((4 * b) * x / sqrt v) / sqrt 2) ^ 2 / 2))
      / (2 * π)) / sqrt v)

def posteriorSlope (b v : ℝ) : ℝ := 2 * (v + 2 * b ^ 2) / v

theorem posteriorSlope_pos (b : ℝ) {v : ℝ} (hv : 0 < v) : 0 < posteriorSlope b v := by
  unfold posteriorSlope
  positivity

theorem jointProfile_factor (b x : ℝ) {v : ℝ} (hv : 0 < v) :
    jointProfile b v x = jointProfile b v 0 * exp (-posteriorSlope b v * x ^ 2) := by
  have E : -posteriorSlope b v * x ^ 2 =
      -2 * x ^ 2 + -(((4 * b) * x / sqrt v) / sqrt 2) ^ 2 / 2 := by
    unfold posteriorSlope
    rw [div_pow, div_pow, Real.sq_sqrt hv.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
    ring
  unfold jointProfile
  rw [E, Real.exp_add]
  simp only [mul_zero, zero_div, zero_pow (by decide : 2 ≠ 0), neg_zero, exp_zero]
  ring

theorem jointProfile_integral (b : ℝ) {v : ℝ} (hv : 0 < v) :
    (∫ x : ℝ, jointProfile b v x) =
      jointProfile b v 0 * sqrt (π / posteriorSlope b v) := by
  have e : jointProfile b v = fun x => jointProfile b v 0 * exp (-posteriorSlope b v * x ^ 2) :=
    funext fun x => jointProfile_factor b x hv
  conv_lhs => rw [e, integral_const_mul, integral_gaussian]

theorem jointProfile_normalizer (b : ℝ) {v : ℝ} (hv : 0 < v) :
    (∫ x : ℝ, jointProfile b v x) = (sqrt (4 * π * (v + 2 * b ^ 2)))⁻¹ := by
  have hs := posteriorSlope_pos b hv
  have H : 0 < jointProfile b v 0 := by unfold jointProfile; positivity
  have A : jointProfile b v 0 ^ 2 = 1 / (2 * π ^ 2 * v) := by
    simp only [jointProfile, mul_zero, zero_div, zero_pow (by decide : 2 ≠ 0),
      neg_zero, exp_zero, mul_pow, div_pow, inv_pow, one_pow]
    rw [Real.sq_sqrt (by positivity : 0 ≤ π / 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by positivity : 0 ≤ 2 * π), Real.sq_sqrt hv.le]
    field_simp
  rw [jointProfile_integral b hv]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, A, Real.sq_sqrt (by positivity), inv_pow, Real.sq_sqrt (by positivity)]
  unfold posteriorSlope
  field_simp
  ring

/-- After normalizing the size atom, the limiting side law is Gaussian
with variance `v / (4 * (v + 2 * b ^ 2))`. -/
theorem jointProfile_posterior (b x : ℝ) {v : ℝ} (hv : 0 < v) :
    jointProfile b v x / (∫ t : ℝ, jointProfile b v t) =
      exp (-posteriorSlope b v * x ^ 2) / sqrt (π / posteriorSlope b v) := by
  have H : 0 < jointProfile b v 0 := by unfold jointProfile; positivity
  rw [jointProfile_integral b hv, jointProfile_factor b x hv, mul_div_mul_left _ _ H.ne']

/-- Divide the moving side atom times the exact-size likelihood by the
unconditional size mass. The common positive scaling cancels exactly. -/
theorem conditioned_side_limit (b x : ℝ) {v : ℝ} (hv : 0 < v)
    (side likelihood mass scale : ℕ → ℝ) (hp : ∀ n, 0 < scale n)
    (hjoint : Tendsto (fun n => side n * (scale n * likelihood n)) atTop (𝓝 (jointProfile b v x)))
    (hmass : Tendsto (fun n => scale n * mass n) atTop (𝓝 (∫ t : ℝ, jointProfile b v t))) :
    Tendsto (fun n => side n * likelihood n / mass n) atTop
      (𝓝 (exp (-posteriorSlope b v * x ^ 2) / sqrt (π / posteriorSlope b v))) := by
  have hm : 0 < ∫ t : ℝ, jointProfile b v t := by rw [jointProfile_normalizer b hv]; positivity
  rw [← jointProfile_posterior b x hv]
  apply (hjoint.div hmass hm.ne').congr'
  filter_upwards with n
  change side n * (scale n * likelihood n) / (scale n * mass n) = _
  rw [mul_left_comm, mul_div_mul_left _ _ (hp n).ne']

#print axioms jointProfile_normalizer
#print axioms conditioned_side_limit
/-- A size-conditioned local limit upgrades to convergence in total
variation for the dequantized side. It suffices to identify the joint
density and its *total* mass in the limit. No uniform bound on the
normalized densities or positivity assumption at small sizes is needed. -/
theorem conditioned_side_L1 (b : ℝ) {v : ℝ} (hv : 0 < v)
    (D : ℕ → ℝ → ℝ) (mass : ℕ → ℝ)
    (hD : ∀ n x, 0 ≤ D n x)
    (hjoint : ∀ x, Tendsto (fun n => D n x) atTop (𝓝 (jointProfile b v x)))
    (hsum : ∀ᶠ n in atTop, (∫ x, D n x) = mass n)
    (hmass : Tendsto mass atTop (𝓝 (∫ x, jointProfile b v x))) :
    Tendsto (fun n => ∫ x, |D n x / mass n -
      exp (-posteriorSlope b v * x ^ 2) / sqrt (π / posteriorSlope b v)|) atTop (𝓝 0) := by
  let G := fun x : ℝ => exp (-posteriorSlope b v * x ^ 2) / sqrt (π / posteriorSlope b v)
  let F := fun n x => D n x / mass n
  have hp := posteriorSlope_pos b hv
  have hg (x) : 0 ≤ G x := by unfold G; positivity
  have ig : (∫ x, G x) = 1 := by
    unfold G
    rw [integral_div, integral_gaussian, div_self (by positivity)]
  have gi : Integrable G := Integrable.of_integral_ne_zero (by rw [ig]; norm_num)
  have pm : 0 < ∫ x, jointProfile b v x := by rw [jointProfile_normalizer b hv]; positivity
  have hf : ∀ᶠ n in atTop, (∀ x, 0 ≤ F n x) ∧ (∫ x, F n x) = 1 := by
    filter_upwards [hsum, hmass.eventually (lt_mem_nhds pm)] with n en hn
    refine ⟨fun x => div_nonneg (hD n x) hn.le, ?_⟩
    unfold F
    rw [integral_div, en, div_self hn.ne']
  have lg (x) : Tendsto (fun n => F n x) atTop (𝓝 (G x)) := by
    unfold G
    rw [← jointProfile_posterior b x hv]
    exact (hjoint x).div hmass pm.ne'
  let overlap := fun n x => min (F n x) (G x)
  have hmin : ∀ᶠ n in atTop, Integrable (F n) ∧ Integrable (overlap n) ∧
      ∀ x, ‖overlap n x‖ ≤ G x := by
    filter_upwards [hf] with n hn
    have fi : Integrable (F n) := Integrable.of_integral_ne_zero (by rw [hn.2]; norm_num)
    have bound (x) : ‖overlap n x‖ ≤ G x := by
      rw [Real.norm_of_nonneg (le_min (hn.1 x) (hg x))]
      exact min_le_right _ _
    exact ⟨fi, gi.mono' (fi.aemeasurable.min gi.aemeasurable).aestronglyMeasurable
      (ae_of_all _ bound), bound⟩
  have conv : Tendsto (fun n => ∫ x, overlap n x) atTop (𝓝 (∫ x, G x)) := by
    apply tendsto_integral_filter_of_dominated_convergence G
    · exact hmin.mono fun _ h => h.2.1.aestronglyMeasurable
    · exact hmin.mono fun _ h => ae_of_all _ h.2.2
    · exact gi
    · refine ae_of_all _ fun x => ?_
      simpa only [min_self] using (lg x).min (tendsto_const_nhds (x := G x))
  rw [ig] at conv
  have lim := (tendsto_const_nhds (x := (2 : ℝ))).sub (conv.const_mul 2)
  rw [show (2 : ℝ) - 2 * 1 = 0 by norm_num] at lim
  apply lim.congr'
  filter_upwards [hf, hmin] with n hn hm
  have E (x) : |F n x - G x| = F n x + G x - 2 * overlap n x := by
    unfold overlap
    rcases le_total (F n x) (G x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  change 2 - 2 * (∫ x, overlap n x) = ∫ x, |F n x - G x|
  simp_rw [E]
  have ia : Integrable (fun x => F n x + G x) := hm.1.add gi
  rw [integral_sub ia (hm.2.1.const_mul 2), integral_add hm.1 gi,
    integral_const_mul, hn.2, ig]
  ring

#print axioms conditioned_side_L1
end KiwiLean.R007.SideCLT
