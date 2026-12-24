import KiwiLean.R411.HalfLineKernel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The first half-line test for Karlin's endpoint problem

We deduce a logarithmic mean-value bound for the actual rational jets of (14).
For an integrable signed mode chain with the prescribed initial transform and
boundary data, integration by parts identifies all jets, and differentiation
under the integral sign realizes the bound by the weight of the first test.
-/

namespace KiwiLean.R411

open MeasureTheory Set Filter
open scoped Topology

theorem laplaceJet_differentiableAt (n i : ℕ) {z : ℝ} (hz : 0 < z) :
    DifferentiableAt ℝ (fun x => laplaceJet n x i) z := by
  induction i with
  | zero =>
    have hd : DifferentiableAt ℝ (denom n) z := by
      unfold denom
      exact DifferentiableAt.fun_sum fun j _ =>
        differentiableAt_const _ |>.mul (differentiableAt_id.pow j)
    simp only [laplaceJet]
    exact (differentiableAt_const _).sub
      ((differentiableAt_id.pow n).div hd (denom_pos hz.le).ne')
  | succ i ih =>
    simp only [laplaceJet]
    exact (differentiableAt_const _).sub (differentiableAt_id.mul ih)

private theorem log_mean_value (f : ℝ → ℝ)
    (hf : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ f x)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ z ∈ Ioo a b, Real.log (b/a) * (-z * deriv f z) = f a - f b := by
  have hc : ContinuousOn f (Icc a b) :=
    fun x hx => (hf x (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ f (Ioo a b) :=
    fun x hx => (hf x (ha.trans hx.1)).differentiableWithinAt
  have hcl : ContinuousOn Real.log (Icc a b) := fun _ hx =>
    (Real.continuousAt_log (ha.trans_le hx.1).ne').continuousWithinAt
  have hdl : DifferentiableOn ℝ Real.log (Ioo a b) := fun _ hx =>
    (Real.hasDerivAt_log (ha.trans hx.1).ne').differentiableAt.differentiableWithinAt
  obtain ⟨z, hz, he⟩ := exists_ratio_deriv_eq_ratio_slope f hab hc hd Real.log hcl hdl
  refine ⟨z, hz, ?_⟩
  rw [Real.deriv_log] at he
  rw [Real.log_div (ha.trans hab).ne' ha.ne', mul_left_comm, he]
  have hzp := ha.trans hz.1
  field_simp
  ring

/-- At some positive scale the jet slope realizes the first-test lower bound
with the exact logarithmic constant. -/
theorem first_test_slope {n i : ℕ} (hi : i+2 < n) :
    let R := coeff n i / coeff n (i+1)
    let S := coeff n (i+1) / coeff n (i+2)
    ∃ z ∈ Ioo (1 / (2*R)) (2/R),
      1 / (1 + S / (2*R)) - 1/3 ≤
        Real.log 4 * (-z * deriv (fun x => laplaceJet n x (i+1)) z) / coeff n (i+1) := by
  let R := coeff n i / coeff n (i+1)
  let S := coeff n (i+1) / coeff n (i+2)
  have hc := coeff_pos (show i + 1 ≤ n by omega)
  have hr : 0 < R := div_pos (coeff_pos (by omega)) hc
  have ha : 0 < 1 / (2*R) := by positivity
  have hb : 0 < 2/R := by positivity
  have hab : 1 / (2*R) < 2/R := by field_simp; norm_num
  obtain ⟨z, hz, he⟩ := log_mean_value (fun x => laplaceJet n x (i+1))
    (fun _ hx => laplaceJet_differentiableAt _ _ hx) ha hab
  refine ⟨z, hz, ?_⟩
  rw [show (2/R) / (1/(2*R)) = 4 by field_simp; ring] at he
  rw [he, sub_div]
  have hlo := (laplaceJet_squeeze hi ha.le).1
  have hhi := (laplaceJet_squeeze hi hb.le).2
  rw [show 1/(2*R) * S = S/(2*R) by ring] at hlo
  rw [show 1 + 2/R * R = 3 by rw [div_mul_cancel₀ _ hr.ne']; norm_num] at hhi
  exact sub_le_sub hlo hhi

/-- Real half-line transform with the sign convention of §5. -/
noncomputable def halfLaplace (h : ℝ → ℝ) (z : ℝ) :=
  ∫ y in Ioi (0 : ℝ), Real.exp (-z*y) * h y

private theorem exp_le_one {z y : ℝ} (hz : 0 < z) (hy : 0 < y) :
    ‖Real.exp (-z*y)‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.le) hy.le

private theorem weighted_integrable {h : ℝ → ℝ} (hc : Continuous h)
    (hi : IntegrableOn h (Ioi 0)) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun y => Real.exp (-z*y) * h y) (Ioi 0) := by
  refine hi.norm.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one hz hy)

/-- Integration by parts for two successive signed modes. -/
theorem halfLaplace_step {h g : ℝ → ℝ} (hc : Continuous h) (gc : Continuous g)
    (hi : IntegrableOn h (Ioi 0)) (gi : IntegrableOn g (Ioi 0))
    (hd : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt h (-g y) y)
    (ht : Tendsto h atTop (𝓝 0)) {z : ℝ} (hz : 0 < z) :
    halfLaplace g z = h 0 - z * halfLaplace h z := by
  let u := fun y : ℝ => Real.exp (-z*y)
  have hu : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt u (-z * u y) y := by
    intro y _
    simpa [u, mul_comm] using ((hasDerivAt_id' y).const_mul (-z)).exp
  have hz0 : Tendsto (u * h) (𝓝[>] 0) (𝓝 (h 0)) := by
    have hu0 : Continuous u := by unfold u; fun_prop
    simpa [u] using (hu0.mul hc).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  have huTop : Tendsto u atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hz))
  have hTop : Tendsto (u * h) atTop (𝓝 0) := by simpa [Pi.mul_def] using huTop.mul ht
  have h1 : IntegrableOn (u * (fun y => -g y)) (Ioi 0) := by
    simpa [u, Pi.mul_def] using (weighted_integrable gc gi hz).neg
  have h2 : IntegrableOn ((fun y => -z * u y) * h) (Ioi 0) := by
    simpa [u, Pi.mul_def, IntegrableOn, mul_assoc] using (weighted_integrable hc hi hz).const_mul (-z)
  have he := integral_Ioi_mul_deriv_eq_deriv_mul hu hd h1 h2 hz0 hTop
  simp only [u, mul_neg, integral_neg, mul_assoc, integral_const_mul] at he
  unfold halfLaplace
  linarith only [he]

/-- Analytic data used from the decaying modes of M, with signs incorporated:
`h i = (-1)^(i+1) H_*^(i)`. The transform is specified only at order zero. -/
structure SignedModes (n : ℕ) (h : ℕ → ℝ → ℝ) : Prop where
  cont : ∀ i < n, Continuous (h i)
  integrable : ∀ i < n, IntegrableOn (h i) (Ioi 0)
  moment : ∀ i < n, IntegrableOn (fun y => y * h i y) (Ioi 0)
  decay : ∀ i < n, Tendsto (h i) atTop (𝓝 0)
  step : ∀ i, i+1 < n → ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (h i) (-h (i+1) y) y
  boundary : ∀ i, i+1 < n → h i 0 = coeff n (i+1)
  initial : ∀ z : ℝ, 0 < z → halfLaplace (h 0) z = 1 - z^n / denom n z

theorem SignedModes.transform {n i : ℕ} {h : ℕ → ℝ → ℝ} (hm : SignedModes n h)
    (hi : i < n) {z : ℝ} (hz : 0 < z) : halfLaplace (h i) z = laplaceJet n z i := by
  induction i with
  | zero => exact hm.initial z hz
  | succ i ih =>
    have hi' : i < n := by omega
    rw [halfLaplace_step (hm.cont i hi') (hm.cont _ hi) (hm.integrable i hi')
      (hm.integrable _ hi) (hm.step i hi) (hm.decay i hi') hz,
      hm.boundary i hi, ih hi', laplaceJet]

/-- Dominated differentiation of the transform with a finite first moment. -/
theorem halfLaplace_hasDerivAt {h : ℝ → ℝ} (hc : Continuous h)
    (hi : IntegrableOn h (Ioi 0)) (hm : IntegrableOn (fun y => y * h y) (Ioi 0))
    {z : ℝ} (hz : 0 < z) :
    HasDerivAt (halfLaplace h) (-halfLaplace (fun y => y * h y) z) z := by
  let F := fun x y : ℝ => Real.exp (-x*y) * h y
  let D := fun x y : ℝ => -(Real.exp (-x*y) * (y * h y))
  have hd : ∀ y x : ℝ, HasDerivAt (fun t => F t y) (D x y) x := by
    intro y x
    convert (((hasDerivAt_id' x).neg.mul_const y).exp.mul_const (h y)) using 1
    simp only [D, Pi.neg_apply]
    ring
  have hb : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), ∀ x ∈ Ioi (0 : ℝ),
      ‖D x y‖ ≤ ‖y * h y‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    intro x hx
    unfold D
    rw [norm_neg, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one hx hy)
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (Ioi_mem_nhds hz)
    (Eventually.of_forall fun _ => Continuous.aestronglyMeasurable (by unfold F; fun_prop))
    (weighted_integrable hc hi hz)
    (Continuous.aestronglyMeasurable (by unfold D; fun_prop))
    hb hm.norm (Eventually.of_forall fun y x _ => hd y x)
  simpa only [D, integral_neg] using! he.2

/-- The first weight of §5 realizes the derivative in the scale variable. -/
theorem SignedModes.first_weight {n i : ℕ} {h : ℕ → ℝ → ℝ} (hm : SignedModes n h)
    (hi : i < n) {z : ℝ} (hz : 0 < z) :
    (∫ y in Ioi (0 : ℝ), z*y*Real.exp (-z*y) * h i y) =
      -z * deriv (fun x => laplaceJet n x i) z := by
  have hd := halfLaplace_hasDerivAt (hm.cont i hi) (hm.integrable i hi) (hm.moment i hi) hz
  have he : HasDerivAt (fun x => laplaceJet n x i)
      (-halfLaplace (fun y => y * h i y) z) z := by
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hz] with x hx
    exact (hm.transform hi hx).symm
  rw [he.deriv, neg_mul_neg, halfLaplace, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  ring

/-- The normalized first-test bound of (17), before the Fourier norm estimate
and dilation. The signed modes are the only input beyond the order restriction. -/
theorem SignedModes.first_test {n i : ℕ} {h : ℕ → ℝ → ℝ} (hm : SignedModes n h)
    (hi : i+2 < n) :
    let R := coeff n i / coeff n (i+1)
    let S := coeff n (i+1) / coeff n (i+2)
    ∃ z ∈ Ioo (1 / (2*R)) (2/R),
      1.44 * (1 / (1 + S / (2*R)) - 1/3) ≤
        2 * |∫ y in Ioi (0 : ℝ), z*y*Real.exp (-z*y) * h (i+1) y| / coeff n (i+1) := by
  obtain ⟨z, hz, he⟩ := first_test_slope hi
  have hc := coeff_pos (show i + 1 ≤ n by omega)
  have hc' := coeff_pos (show i ≤ n by omega)
  have hz' : 0 < z := lt_trans (by positivity) hz.1
  refine ⟨z, hz, ?_⟩
  rw [hm.first_weight (by omega) hz']
  have hl : 1.44 * Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  refine le_trans (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 1.44)) ?_
  rw [← mul_div_assoc, ← mul_assoc]
  apply div_le_div_of_nonneg_right _ hc.le
  exact le_trans (mul_le_mul_of_nonneg_left (le_abs_self _)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1.44) (Real.log_pos (by norm_num : (1 : ℝ) < 4)).le))
    (mul_le_mul_of_nonneg_right hl (abs_nonneg _))

#print axioms first_test_slope
#print axioms SignedModes.transform
#print axioms SignedModes.first_test

end KiwiLean.R411
