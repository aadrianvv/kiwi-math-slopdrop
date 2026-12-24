module

public import KiwiLean.P5a.ClockCoarseInterval

/-!
# Preliminary occupation estimate

Summing the uniform comparison down to the singleton level bounds the
optimal occupation by the root width times a cubic logarithmic factor.
-/

@[expose] public section

namespace KiwiLean.P5a.ClockGrid

open Finset Real
open scoped BigOperators

variable {K : ℝ → ℝ} {S : ℕ → ℝ} {z : ℕ → ℤ} {n d : ℕ} {r : ℤ} {C L ρ M : ℝ}

private theorem coarse_quadratic (hρ : 0 ≤ ρ) (hM : 0 ≤ M) (hC : 0 ≤ C) (hL : 1 ≤ L)
    (h : ρ ≤ M + 4 * C * L * (√(ρ * L) + L)) :
    ρ ≤ (2 * M + 16 * C^2 + 8 * C) * L^3 := by
  have hL' := zero_le_one.trans hL
  have hsq := sq_nonneg (√ρ - 4 * C * L * √L)
  rw [sub_sq, mul_pow, sq_sqrt hρ, sq_sqrt hL'] at hsq
  rw [sqrt_mul hρ] at h
  have h₁ := le_mul_of_one_le_right hM (one_le_pow₀ hL (n := 3))
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide : 2 ≤ 3)) hC
  linarith only [hsq, h, h₁, h₂]

/-- It suffices to have comparison bounds for a single optimizing schedule. -/
theorem preliminary_of_optimal (hK : ∀ x, 0 ≤ K x) (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hd : (d : ℝ) ≤ 2 * L) (hn : (n : ℝ) ≤ ((2 : ℝ)^d)^2)
    (hM : ∀ x : ℝ, ∀ B : Finset ℤ, (∑ i ∈ B, K (x - i)) ≤ M)
    (hz : IsSchedule r (2^d) z) (hopt : occupation K S n r (2^d) = scheduleScore K S n z)
    (he : ∀ m < d, CoarseComparison K S z n r d m C L) :
    occupation K S n r (2^d) / (2 : ℝ)^d ≤ (2 * M + 16 * C^2 + 8 * C) * L^3 := by
  have hL' := zero_le_one.trans hL
  have hM' : 0 ≤ M := by simpa using hM 0 ∅
  have hρ : 0 ≤ occupation K S n r (2^d) / (2 : ℝ)^d :=
    div_nonneg (occupation_nonneg hK S n r (by positivity)) (by positivity)
  have hroot : (𝔼 p, density K S z n r d 0 p) ≤ M := by
    refine (density_root hM hz).trans ?_
    rw [div_le_iff₀ (by positivity), mul_comm M]
    exact mul_le_mul_of_nonneg_right hn hM'
  have h := (abs_le.mp (coarse_mean_change hK hC hL' hz le_rfl le_rfl he)).2
  rw [density_last hz, ← hopt] at h
  apply coarse_quadratic hρ hM' hC hL
  have hstep := mul_le_mul_of_nonneg_left hd (show 0 ≤
    2 * C * (√(occupation K S n r (2^d) / (2 : ℝ)^d * L) + L) by positivity)
  linarith only [h, hroot, hstep]

/-- Uniform block comparisons yield the preliminary bound by choosing an
attaining monotone schedule. -/
theorem preliminary_occupation (hK : ∀ x, 0 ≤ K x) (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hd : (d : ℝ) ≤ 2 * L) (hn : (n : ℝ) ≤ ((2 : ℝ)^d)^2)
    (hM : ∀ x : ℝ, ∀ B : Finset ℤ, (∑ i ∈ B, K (x - i)) ≤ M)
    (he : ∀ z, IsSchedule r (2^d) z → ∀ m < d, CoarseComparison K S z n r d m C L) :
    occupation K S n r (2^d) / (2 : ℝ)^d ≤ (2 * M + 16 * C^2 + 8 * C) * L^3 := by
  obtain ⟨z, hz, hopt⟩ := occupation_attained K S n r (by positivity : 0 < 2^d)
  exact preliminary_of_optimal hK hC hL hd hn hM hz hopt (he z hz)

/-- Apply the preliminary bound directly to the simultaneous comparison
of integer clock targets. -/
theorem IntervalComparison.preliminary (he : IntervalComparison K S n r (2^d) C L)
    (hK : ∀ x, 0 ≤ K x) (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hd : (d : ℝ) ≤ 2 * L) (hn : (n : ℝ) ≤ ((2 : ℝ)^d)^2)
    (hM : ∀ x : ℝ, ∀ B : Finset ℤ, (∑ i ∈ B, K (x - i)) ≤ M) :
    occupation K S n r (2^d) / (2 : ℝ)^d ≤ (2 * M + 256 * C^2 + 32 * C) * L^3 := by
  rw [show 2 * M + 256 * C^2 + 32 * C = 2 * M + 16 * (4 * C)^2 + 8 * (4 * C) by ring]
  exact preliminary_occupation hK (by positivity) hL hd hn hM
    (fun _ hz _ hm => he.coarse hK hC (zero_le_one.trans hL) hz.1 hm)

end KiwiLean.P5a.ClockGrid
