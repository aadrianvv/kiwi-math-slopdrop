module

public import KiwiLean.P5a.LogCube

/-!
# Interpolation of upper bounds from squared dyadic horizons

A horizon between two consecutive powers of four fits into four blocks
at the smaller horizon. Subadditivity lets us keep both the square root
and the logarithmic factor at the smaller scale.
-/

@[expose] public section
namespace KiwiLean.P5a

open Filter MeasureTheory Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

theorem IID.upper_of_dyadic_rpow (h : IID X μ) {p : ℝ} (hp : 0 ≤ p) {C : ℝ} (hc : 0 < C)
    (he : ∀ᶠ N : ℕ in atTop, meanLis X μ ((2^N)^2) ≤ C * (2:ℝ)^N * (N:ℝ)^p) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, meanLis X μ n ≤ K * √n * (log n)^p := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  obtain ⟨k, hk⟩ := eventually_atTop.1 he
  refine ⟨4 * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop ((4:ℕ)^k)] with n hn
  obtain ⟨N, hl, hu⟩ := exists_nat_pow_near
    ((one_le_pow₀ (by decide : (1 : ℕ) ≤ 4)).trans hn) (by decide : (1 : ℕ) < 4)
  have hN := (pow_lt_pow_iff_right₀ (by decide : (1 : ℕ) < 4)).mp (hn.trans_lt hu)
  have heq : (4:ℕ)^N = (2^N)^2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [heq] at hl
  rw [pow_succ', heq] at hu
  have hs : (2:ℝ)^N ≤ √n :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast hl)
  have hlog : (N:ℝ) ≤ log n := (log_dyadic_lower N).trans
    (log_le_log (by positivity) (Nat.cast_le.mpr hl))
  calc
    _ ≤ (↑(4:ℕ) : ℝ) * meanLis X μ ((2^N)^2) :=
      (h.mean_mono hu.le).trans (h.mean_mul _ _)
    _ ≤ 4 * (C * √n * (log n)^p) := by
      rw [Nat.cast_ofNat]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (hk N (by omega)).trans (mul_le_mul (mul_le_mul_of_nonneg_left hs hc.le)
        (rpow_le_rpow (Nat.cast_nonneg N) hlog hp) (by positivity) (by positivity))
    _ = _ := by ring

end KiwiLean.P5a
