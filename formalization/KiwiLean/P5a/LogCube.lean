module

public import KiwiLean.P5a.ClockPreliminary
public import KiwiLean.P5a.ClockUniform
public import KiwiLean.P5a.MeanUpper

/-!
# A cubic logarithmic upper bound for centered walks

The uniform interval comparison, used at every spatial level, bounds
occupation on a deterministic root. Localization and the lower tail relative
to the mean turn this event estimate into an expectation bound. Passing to
the next squared dyadic width costs only a constant factor.
-/

@[expose] public section

namespace KiwiLean.P5a

open Filter MeasureTheory Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

noncomputable def cubeConstant (μ : Measure Ω) (X : ℕ → Ω → ℝ) : ℝ :=
  2 * (4 * (∫ ω, X 0 ω ^ 2 ∂μ) + 2 * ∫ ω, |X 0 ω| ∂μ) +
    256 * clockIntervalConstant μ X ^ 2 + 32 * clockIntervalConstant μ X

theorem ClockLaw.cubeConstant_pos (h : ClockLaw X μ) : 0 < cubeConstant μ X := by
  have hv := h.variance
  have h₁ : 0 ≤ ∫ ω, |X 0 ω| ∂μ := integral_nonneg fun _ => abs_nonneg _
  have hc := clockIntervalConstant_pos h
  unfold cubeConstant
  positivity

/-- Uniformly over schedules in one fixed root, with exceptional
probability at most `n⁻³`. -/
theorem ClockLaw.log_cube_event (h : ClockLaw X μ) (r : ℤ) {d n : ℕ}
    (hn : 2 ≤ n) (hH : 2^d ≤ n) (hH' : n ≤ (2^d)^2)
    (hL : 1 ≤ log n) (hd : (d : ℝ) ≤ 2 * log n) :
    ∃ B : Set Ω, μ.real B ≤ 1 / (n : ℝ)^3 ∧
      ∀ ω ∉ B, occupation (clock μ (X 0)) (walk (sample X ω)) n r (2^d) ≤
        cubeConstant μ X * (log n)^3 * (2 : ℝ)^d := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  obtain ⟨B, hb, hcomp⟩ := h.uniform_interval r hH hn
  refine ⟨B, hb, fun ω hω => ?_⟩
  have hi : ClockGrid.IntervalComparison (clock μ (X 0)) (walk (sample X ω)) n r (2^d)
      (clockIntervalConstant μ X) (log n) := hcomp ω hω
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2^d)).mp
    (hi.preliminary (clock_nonneg (h.square.integrable (by norm_num)) h.centered)
      (clockIntervalConstant_pos h).le hL hd (by exact_mod_cast hH')
      (sum_clock_le h.square h.centered))

theorem log_dyadic_lower (N : ℕ) : (N : ℝ) ≤ log (↑((2^N)^2 : ℕ) : ℝ) := by
  have h₂ := log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by positivity)
  rw [log_inv] at h₂
  have h : 1 / 2 ≤ log 2 := by linarith
  push_cast
  rw [log_pow, log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg N)]

/-- Comparison of the root width, the squared dyadic horizon and its logarithm. -/
theorem dyadic_root_geometry {N k : ℕ} (hk : k + 1 ≤ N) :
    2 ≤ (2^N : ℕ)^2 ∧ 2^(N+k+1) ≤ (2^N : ℕ)^2 ∧ (2^N : ℕ)^2 ≤ (2^(N+k+1))^2 ∧
    1 ≤ log (↑((2^N)^2 : ℕ) : ℝ) ∧ (↑(N+k+1 : ℕ) : ℝ) ≤ 2 * log (↑((2^N)^2 : ℕ) : ℝ) := by
  have hn : 2 ≤ (2 ^ N : ℕ)^2 := by
    rw [← pow_mul]
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ N*2 by omega)
  have hH : 2^(N+k+1) ≤ (2^N : ℕ)^2 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hH' : (2^N : ℕ)^2 ≤ (2^(N+k+1))^2 :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega)) 2
  have hL := log_dyadic_lower N
  have hd : (↑(N+k+1 : ℕ) : ℝ) ≤ 2 * log (↑((2^N)^2 : ℕ) : ℝ) :=
    (show (↑(N+k+1 : ℕ) : ℝ) ≤ 2 * N by exact_mod_cast (show N+k+1 ≤ 2*N by omega)).trans
      (mul_le_mul_of_nonneg_left hL (by norm_num))
  exact ⟨hn, hH, hH', le_trans (by exact_mod_cast (show 1 ≤ N by omega)) hL, hd⟩

/-- Combine the occupation estimate with any valid localization at the
given squared dyadic horizon. -/
theorem ClockLaw.log_cube_dyadic (h : ClockLaw X μ) {N k : ℕ} (hk : k + 1 ≤ N)
    {A : Set Ω} (ha : μ.real A ≤ 1 / 8)
    (hr : ∀ ω ∉ A, ∀ t < (2^N)^2, |walk (sample X ω) t| ≤ (2 : ℝ)^(N+k)) :
    meanLis X μ ((2^N)^2) ≤
      8 * (cubeConstant μ X * (log (↑((2^N)^2 : ℕ) : ℝ))^3 * (2 : ℝ)^(N+k+1)) := by
  obtain ⟨hn, hH, hH', hL, hd⟩ := dyadic_root_geometry hk
  obtain ⟨B, hb, hu⟩ := h.log_cube_event (-(2^(N+k) : ℤ)) hn hH hH' hL hd
  apply h.mean_le_of_root _ _ (by positivity) ha _ hr hu
  exact hb.trans (one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast (show 8 ≤ ((2^N : ℕ)^2)^3 from Nat.pow_le_pow_left hn 3)))

/-- The next squared dyadic horizon has logarithm at most twice that of
the given horizon. The padded root is at most a fixed multiple of `√n`. -/
theorem log_cube_interpolation {n N k : ℕ} (hN : 1 ≤ N) (hn : (2^N)^2 ≤ n)
    {C : ℝ} (hC : 0 < C) :
    8 * (C * (log (↑((2^(N+1))^2 : ℕ) : ℝ))^3 * (2 : ℝ)^(N+1+k+1)) ≤
      (64 * C * (2 : ℝ)^(k+2)) * √n * (log n)^3 := by
  have h₁ : ((2 : ℝ)^N)^2 ≤ n := by exact_mod_cast hn
  have hs : (2 : ℝ)^(N+1+k+1) ≤ √n * (2 : ℝ)^(k+2) := by
    rw [show N+1+k+1 = N+(k+2) by omega, pow_add]
    exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le h₁) (by positivity)
  have hl : log (↑((2^(N+1))^2 : ℕ) : ℝ) ≤ 2 * log n := by
    have h := Real.log_le_log (by positivity) h₁
    push_cast
    rw [log_pow, log_pow] at h ⊢
    push_cast at h ⊢
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith only [h, mul_le_mul_of_nonneg_right hN' (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
  have hlog := (Nat.cast_nonneg _ : (0 : ℝ) ≤ ↑(N+1 : ℕ)).trans (log_dyadic_lower (N+1))
  have hpow := pow_le_pow_left₀ hlog hl 3
  calc
    _ ≤ 8 * (C * (2 * log n)^3 * (√n * (2 : ℝ)^(k+2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hpow hC.le) hs
        (by positivity) (mul_nonneg hC.le ((pow_nonneg hlog _).trans hpow))) (by norm_num)
    _ = _ := by ring

/-- Cubic logarithmic bound with the clock already normalized. -/
theorem ClockLaw.log_cube_upper (h : ClockLaw X μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, meanLis X μ n ≤ C * √n * (log n)^3 := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  obtain ⟨k, hk⟩ := h.toIID.dyadic_localization h.square h.centered
  have hc := h.cubeConstant_pos
  refine ⟨64 * cubeConstant μ X * (2 : ℝ)^(k+2), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop ((4 : ℕ)^(k+1))] with n hn
  obtain ⟨N, hl, hu⟩ := exists_nat_pow_near
    ((one_le_pow₀ (by decide : (1 : ℕ) ≤ 4)).trans hn) (by decide : (1 : ℕ) < 4)
  have hN := (pow_lt_pow_iff_right₀ (by decide : (1 : ℕ) < 4)).mp (hn.trans_lt hu)
  have he (i : ℕ) : (2^i : ℕ)^2 = 4^i := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  obtain ⟨A, ha, hr⟩ := hk (N+1)
  refine (h.toIID.mean_mono (hu.trans_eq (he (N+1)).symm).le).trans ?_
  exact (h.log_cube_dyadic (by omega : k+1 ≤ N+1) ha hr).trans
    (log_cube_interpolation (by omega) ((he N).trans_le hl) hc)

/-- Every iid real walk with centered increments of positive finite variance
has expected weak LIS at most `C √n (log n)³` for all sufficiently large n. -/
theorem CenteredWalk.log_cube_upper (h : CenteredWalk X μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, meanLis X μ n ≤ C * √n * (log n)^3 := by
  obtain ⟨c, hc, hY⟩ := h.normalize
  simpa only [meanLis_scale_pos hc] using hY.log_cube_upper

end KiwiLean.P5a
