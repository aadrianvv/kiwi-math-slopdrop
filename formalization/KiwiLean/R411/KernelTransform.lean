import KiwiLean.R411.HalfLineEstimate

/-! # Recovering the half-line transform from the fundamental solution

For a decaying fundamental solution of the scalar equation `p(D)G = 0` on
the open half-line, integration by parts gives `p(z) L(G)(z) = 1`. We also
recover the traces of the signed high derivatives by taking limits at infinity
in the rational jet recurrence. In particular neither the Laplace transform
nor those higher traces have to be prescribed.
-/

namespace KiwiLean.R411

open MeasureTheory Set Filter
open scoped Topology

/-- Laplace transforms of integrable modes vanish at positive infinity. -/
theorem halfLaplace_tendsto_zero {h : ℝ → ℝ} (hc : Continuous h)
    (hi : IntegrableOn h (Ioi 0)) :
    Tendsto (halfLaplace h) atTop (𝓝 0) := by
  let F := fun z y : ℝ => Real.exp (-z*y) * h y
  have hb : ∀ᶠ z in atTop, ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), ‖F z y‖ ≤ ‖h y‖ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    unfold F
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hz.le) (le_of_lt hy))
  have hl : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)),
      Tendsto (fun z => F z y) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have ht := Real.tendsto_exp_atBot.comp
      (tendsto_id.atTop_mul_const_of_neg (neg_neg_of_pos (show 0 < y from hy)))
    simpa [Function.comp_def, F] using ht.mul_const (h y)
  simpa only [integral_zero] using!
    (tendsto_integral_filter_of_dominated_convergence (F := F) (f := fun _ => 0)
      (fun y => ‖h y‖) (Eventually.of_forall fun _ =>
        Continuous.aestronglyMeasurable (by unfold F; fun_prop)) hb hi.norm hl)

/-- The leading coefficient is the limit after division by the top power. -/
private theorem polynomial_limit (a : ℕ → ℝ) (n : ℕ) :
    Tendsto (fun z : ℝ => (∑ j ∈ Finset.range (n+1), a j * z^j) / z^n)
      atTop (𝓝 (a n)) := by
  have ht : Tendsto (fun z : ℝ => ∑ j ∈ Finset.range n, a j / z^(n-j)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (f := fun j (z : ℝ) => a j / z^(n-j))
      (a := fun _ => 0) (Finset.range n) (fun j hj =>
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop
          (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hj))))
  apply Tendsto.congr' _ (show Tendsto
    (fun z : ℝ => (∑ j ∈ Finset.range n, a j / z^(n-j)) + a n) atTop (𝓝 (a n)) by
      simpa using ht.add_const (a n))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  rw [Finset.sum_range_succ, add_div, mul_div_cancel_right₀ _ (pow_ne_zero _ hz.ne'),
    Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [pow_sub₀ _ hz.ne' (Finset.mem_range.mp hj).le, ← div_eq_mul_inv, div_div_eq_mul_div]

/-- At every admissible order the numerator in (14) has degree below `n`. -/
theorem laplaceJet_tendsto_zero {n i : ℕ} (hi : i < n) :
    Tendsto (fun z => laplaceJet n z i) atTop (𝓝 0) := by
  have hn : 0 < n := by omega
  have hd := polynomial_limit (coeff n) n
  have hu := polynomial_limit (numCoeff n i) n
  rw [coeff_self hn] at hd
  rw [show numCoeff n i n = 0 by simp [numCoeff, hn]] at hu
  have ht := hu.div hd one_ne_zero
  rw [zero_div] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  change numer n i z / z^n / (denom n z / z^n) = laplaceJet n z i
  rw [← laplaceJet_mul_denom hi hz.le, mul_div_assoc,
    mul_div_cancel_right₀ _ (div_ne_zero (denom_pos hz.le).ne' (pow_ne_zero _ hz.ne'))]

/-- Initial value problem for the fundamental solution. Here `g j` denotes
the ordinary derivative of order `j`, so `g n` is the mode `H_*`. -/
structure FundamentalSolution (n : ℕ) (g : ℕ → ℝ → ℝ) : Prop where
  pos : 0 < n
  cont : ∀ j ≤ n, Continuous (g j)
  integrable : ∀ j ≤ n, IntegrableOn (g j) (Ioi 0)
  decay : ∀ j < n, Tendsto (g j) atTop (𝓝 0)
  step : ∀ j < n, ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (g j) (g (j+1) y) y
  trace_zero : ∀ j, j+1 < n → g j 0 = 0
  trace_one : g (n-1) 0 = 1
  ode : ∀ y ∈ Ioi (0 : ℝ), (∑ j ∈ Finset.range (n+1), coeff n j * g j y) = 0

namespace FundamentalSolution

variable {n : ℕ} {g : ℕ → ℝ → ℝ} (hg : FundamentalSolution n g)
include hg

theorem transform_step {j : ℕ} (hj : j < n) {z : ℝ} (hz : 0 < z) :
    halfLaplace (g (j+1)) z = z * halfLaplace (g j) z - g j 0 := by
  have he := halfLaplace_step (hg.cont j hj.le) (hg.cont _ hj).neg
    (hg.integrable j hj.le) (hg.integrable _ hj).neg
    (fun y hy => by simpa using hg.step j hj y hy) (hg.decay j hj) hz
  simp only [halfLaplace, Pi.neg_apply, mul_neg, integral_neg] at he
  unfold halfLaplace
  linarith only [he]

theorem transform_lower {j : ℕ} (hj : j < n) {z : ℝ} (hz : 0 < z) :
    halfLaplace (g j) z = z^j * halfLaplace (g 0) z := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [hg.transform_step (by omega) hz, hg.trace_zero j hj, ih (by omega), pow_succ]
    ring

theorem transform_top {z : ℝ} (hz : 0 < z) :
    halfLaplace (g n) z = z^n * halfLaplace (g 0) z - 1 := by
  have hn := hg.pos
  have he := hg.transform_step (show n-1 < n by omega) hz
  rw [hg.transform_lower (show n-1 < n by omega) hz, hg.trace_one, ← mul_assoc, ← pow_succ',
    Nat.sub_add_cancel hn] at he
  exact he

/-- Apply the Laplace transform to the differential equation. -/
theorem transform_ode {z : ℝ} (hz : 0 < z) :
    (∑ j ∈ Finset.range (n+1), coeff n j * halfLaplace (g j) z) = 0 := by
  let F := fun j y => coeff n j * (Real.exp (-z*y) * g j y)
  have hi : ∀ j ∈ Finset.range (n+1), IntegrableOn (F j) (Ioi 0) := by
    intro j hj
    have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hc := hg.cont j hj'
    unfold F IntegrableOn
    apply Integrable.const_mul
    refine (hg.integrable j hj').norm.mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hz.le) (le_of_lt hy))
  unfold halfLaplace
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum (f := F) _ hi]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  simp only [F, mul_left_comm (coeff n _) (Real.exp _), ← Finset.mul_sum,
    hg.ode y hy, mul_zero, Pi.zero_apply]

/-- The factor 1 in the numerator comes from the trace of order `n-1`. -/
theorem transform {z : ℝ} (hz : 0 < z) :
    halfLaplace (g 0) z = 1 / denom n z := by
  have he := hg.transform_ode hz
  rw [Finset.sum_range_succ, hg.transform_top hz, coeff_self hg.pos, one_mul] at he
  have hs : (∑ j ∈ Finset.range n, coeff n j * halfLaplace (g j) z) =
      (∑ j ∈ Finset.range n, coeff n j * z^j) * halfLaplace (g 0) z := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hg.transform_lower (Finset.mem_range.mp hj) hz, mul_assoc]
  rw [hs] at he
  apply (eq_div_iff (denom_pos hz.le).ne').mpr
  rw [denom, Finset.sum_range_succ, coeff_self hg.pos]
  linarith only [he]

theorem initial {z : ℝ} (hz : 0 < z) :
    halfLaplace (-g n) z = 1 - z^n / denom n z := by
  have he := hg.transform_top hz
  rw [hg.transform hz, mul_one_div] at he
  simp only [halfLaplace, Pi.neg_apply, mul_neg, integral_neg]
  unfold halfLaplace at he
  linarith only [he]

end FundamentalSolution

/-- The higher traces are forced by the differential equation. Indeed,
the difference between the next transformed derivative and the next
rational jet is constant, and both vanish at positive infinity. -/
theorem FundamentalSolution.signedModes {n : ℕ} {g h : ℕ → ℝ → ℝ}
    (hg : FundamentalSolution n g) (h0 : h 0 = -g n)
    (hc : ∀ i < n, Continuous (h i))
    (hi : ∀ i < n, IntegrableOn (h i) (Ioi 0))
    (hm : ∀ i < n, IntegrableOn (fun y => y * h i y) (Ioi 0))
    (ht : ∀ i < n, Tendsto (h i) atTop (𝓝 0))
    (hs : ∀ i, i+1 < n → ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (h i) (-h (i+1) y) y) :
    SignedModes n h := by
  have initial : ∀ z : ℝ, 0 < z → halfLaplace (h 0) z = 1 - z^n / denom n z := by
    rw [h0]
    exact fun _ hz => hg.initial hz
  have step (i : ℕ) (hin : i+1 < n)
      (ih : ∀ z : ℝ, 0 < z → halfLaplace (h i) z = laplaceJet n z i) :
      h i 0 = coeff n (i+1) ∧
        ∀ z : ℝ, 0 < z → halfLaplace (h (i+1)) z = laplaceJet n z (i+1) := by
    have hi' : i < n := by omega
    have he (z : ℝ) (hz : 0 < z) :
        halfLaplace (h (i+1)) z - laplaceJet n z (i+1) = h i 0 - coeff n (i+1) := by
      rw [halfLaplace_step (hc i hi') (hc _ hin) (hi i hi') (hi _ hin)
        (hs i hin) (ht i hi') hz, ih z hz, laplaceJet]
      ring
    have hl := (halfLaplace_tendsto_zero (hc _ hin) (hi _ hin)).sub
      (laplaceJet_tendsto_zero hin)
    rw [sub_zero] at hl
    have he0 : h i 0 - coeff n (i+1) = 0 := by
      apply tendsto_nhds_unique _ hl
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      exact (he z hz).symm
    exact ⟨sub_eq_zero.mp he0, fun z hz => sub_eq_zero.mp ((he z hz).trans he0)⟩
  refine ⟨hc, hi, hm, ht, hs, ?_, initial⟩
  intro i hin
  apply (step i hin ?_).1
  induction i with
  | zero => exact initial
  | succ i ih => exact (step i (by omega) (ih (by omega))).2

#print axioms halfLaplace_tendsto_zero
#print axioms laplaceJet_tendsto_zero
#print axioms FundamentalSolution.transform
#print axioms FundamentalSolution.signedModes

end KiwiLean.R411
