import Mathlib.NumberTheory.Harmonic.Bounds
import KiwiLean.R189.SharpPeelScales

/-!
# R189 small peels: exact harmonic radius budget

The visited positive ranks are a finite set. At each half-step the
rank is visited only once and the radius loses exp(-2/h). Unlike the
coarse budget, the exact result is exp(-2) σ₀ / n². The literal
logarithmic start is bounded below by an explicit positive constant
times (log(n+2))^(-1/β).
-/

noncomputable section

open scoped BigOperators
open KiwiLean.R189.SharpPeelScales

namespace KiwiLean.R189.SharpRadiusBudget

/-- The sharp radius after exactly the recorded visited ranks. -/
def radiusAt (σ₀ : ℝ) (visited : Finset ℕ) : ℝ :=
  σ₀ * Real.exp (-(2 * ∑ j ∈ visited, (j : ℝ)⁻¹))

theorem radiusAt_empty (σ₀ : ℝ) : radiusAt σ₀ ∅ = σ₀ := by simp [radiusAt]

theorem radiusAt_insert {σ₀ : ℝ} {h : ℕ} {visited : Finset ℕ} (fresh : h ∉ visited) :
    radiusAt σ₀ (insert h visited) = nextRadius h (radiusAt σ₀ visited) := by
  rw [radiusAt, nextRadius, radiusAt, Finset.sum_insert fresh]
  have rearrange : -(2 * ((h : ℝ)⁻¹ + ∑ j ∈ visited, (j : ℝ)⁻¹)) =
      -(2 * ∑ j ∈ visited, (j : ℝ)⁻¹) + -(2 / (h : ℝ)) := by
    rw [div_eq_mul_inv]
    ring
  rw [rearrange, Real.exp_add, mul_assoc]

/-- Keep natural rank n in the summation bound: no n+1 replacement
is needed for the sharp exact radius estimate. -/
theorem visited_harmonic_le {n : ℕ} {visited : Finset ℕ}
    (admissible : visited ⊆ Finset.Icc 1 n) :
    ∑ j ∈ visited, (j : ℝ)⁻¹ ≤ 1 + Real.log (n : ℝ) := by
  have smaller := Finset.sum_le_sum_of_subset_of_nonneg admissible
    (fun j _ _ => inv_nonneg.mpr (Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℝ)))
  have full : (∑ j ∈ Finset.Icc 1 n, (j : ℝ)⁻¹) = (harmonic n : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  rw [full] at smaller
  exact smaller.trans (harmonic_le_one_add_log n)

theorem radiusAt_uniform_lower {n : ℕ} (nPositive : 0 < n) {σ₀ : ℝ} (σ₀Nonneg : 0 ≤ σ₀)
    {visited : Finset ℕ} (admissible : visited ⊆ Finset.Icc 1 n) :
    Real.exp (-2) * σ₀ / (n : ℝ) ^ 2 ≤ radiusAt σ₀ visited := by
  have nRealPositive : (0 : ℝ) < (n : ℝ) := by exact_mod_cast nPositive
  have budget := visited_harmonic_le admissible
  have bound : -2 + -(2 * Real.log (n : ℝ)) ≤ -(2 * ∑ j ∈ visited, (j : ℝ)⁻¹) := by
    linarith only [budget]
  have expBound := Real.exp_le_exp.mpr bound
  have expPower : Real.exp (-(2 * Real.log (n : ℝ))) = ((n : ℝ) ^ 2)⁻¹ := by
    rw [Real.exp_neg, mul_comm 2 _, Real.exp_mul, Real.exp_log nRealPositive, Real.rpow_two]
  rw [Real.exp_add, expPower] at expBound
  have multiplied := mul_le_mul_of_nonneg_left expBound σ₀Nonneg
  unfold radiusAt
  convert multiplied using 1
  rw [div_eq_mul_inv]
  ring

theorem radiusAt_le_start {σ₀ : ℝ} (σ₀Nonneg : 0 ≤ σ₀) (visited : Finset ℕ) :
    radiusAt σ₀ visited ≤ σ₀ := by
  have reciprocalNonneg : 0 ≤ ∑ j ∈ visited, (j : ℝ)⁻¹ :=
    Finset.sum_nonneg fun j _ => inv_nonneg.mpr (Nat.cast_nonneg j)
  have expLe : Real.exp (-(2 * ∑ j ∈ visited, (j : ℝ)⁻¹)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [reciprocalNonneg])
  exact (mul_le_mul_of_nonneg_left expLe σ₀Nonneg).trans_eq (mul_one σ₀)

/-- The induction state records only higher visited ranks. This lets
the two sharp updates use h and h−1 without ever repeating a rank. -/
def SharpEligible (β : ℝ) (n h : ℕ) (σ : ℝ) : Prop :=
  ∃ visited : Finset ℕ, visited ⊆ Finset.Icc (h + 1) n ∧ σ = radiusAt (sharpStart β n) visited

theorem sharpEligible_initial (β : ℝ) (n h : ℕ) :
    SharpEligible β n h (sharpStart β n) :=
  ⟨∅, Finset.empty_subset _, (radiusAt_empty _).symm⟩

theorem sharpEligible_next_pair {β σ : ℝ} {n h : ℕ}
    (rank : 2 ≤ h) (budget : h ≤ n) (allowed : SharpEligible β n h σ) :
    SharpEligible β n (h - 2) (nextRadius (h - 1) (nextRadius h σ)) := by
  obtain ⟨visited, higher, rfl⟩ := allowed
  have hFresh : h ∉ visited := by
    intro mem
    have before := (Finset.mem_Icc.mp (higher mem)).1
    omega
  have prevFresh : h - 1 ∉ insert h visited := by
    intro mem
    rcases Finset.mem_insert.mp mem with heq | inside
    · omega
    · have before := (Finset.mem_Icc.mp (higher inside)).1
      omega
  refine ⟨insert (h - 1) (insert h visited), ?_, ?_⟩
  · intro j mem
    apply Finset.mem_Icc.mpr
    rcases Finset.mem_insert.mp mem with rfl | mem
    · exact ⟨by omega, by omega⟩
    rcases Finset.mem_insert.mp mem with rfl | mem
    · exact ⟨by omega, budget⟩
    · obtain ⟨above, below⟩ := Finset.mem_Icc.mp (higher mem)
      exact ⟨by omega, below⟩
  · rw [radiusAt_insert prevFresh, radiusAt_insert hFresh]

theorem sharpEligible_uniform_lower {β σ : ℝ} {n h : ℕ}
    (nPositive : 0 < n) (allowed : SharpEligible β n h σ) :
    Real.exp (-2) * sharpStart β n / (n : ℝ) ^ 2 ≤ σ := by
  obtain ⟨visited, higher, rfl⟩ := allowed
  apply radiusAt_uniform_lower nPositive (sharpStart_pos β n).le
  intro j mem
  obtain ⟨above, below⟩ := Finset.mem_Icc.mp (higher mem)
  exact Finset.mem_Icc.mpr ⟨by omega, below⟩

theorem sharpEligible_le_start {β σ : ℝ} {n h : ℕ} (allowed : SharpEligible β n h σ) :
    σ ≤ sharpStart β n := by
  obtain ⟨visited, _, rfl⟩ := allowed
  exact radiusAt_le_start (sharpStart_pos β n).le visited

/-- A dimension-independent lower coefficient in the literal
small-peel start. -/
def startLogConstant (β : ℝ) : ℝ := min (1 / (2 : ℝ) ^ 13) ((30 : ℝ) ^ (-1 / β))

theorem startLogConstant_pos (β : ℝ) : 0 < startLogConstant β :=
  lt_min (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)

theorem sharpStart_lower_log {β : ℝ} (βPositive : 0 < β) {n : ℕ} (nPositive : 0 < n) :
    startLogConstant β * (Real.log ((n : ℝ) + 2)) ^ (-1 / β) ≤ sharpStart β n := by
  let u := Real.log ((n : ℝ) + 2)
  have nOne : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast nPositive
  have uOne : 1 ≤ u := by
    have logOrder : Real.log 3 ≤ u := Real.log_le_log (by norm_num) (by linarith only [nOne])
    linarith only [logOrder, Real.log_three_gt_d9]
  have uPositive := zero_lt_one.trans_le uOne
  have powerNonpos : -1 / β ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) βPositive.le
  have powLe : u ^ (-1 / β) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le uOne powerNonpos
  change startLogConstant β * u ^ (-1 / β) ≤ min (1 / (2 : ℝ) ^ 13)
    ((10 * (u + 2)) ^ (-1 / β))
  apply le_min
  · exact ((mul_le_mul_of_nonneg_left powLe (startLogConstant_pos β).le).trans_eq
      (mul_one _)).trans (min_le_left _ _)
  · calc
      _ ≤ (30 : ℝ) ^ (-1 / β) * u ^ (-1 / β) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_pos_of_pos uPositive _).le
      _ = (30 * u) ^ (-1 / β) := (Real.mul_rpow (by norm_num) uPositive.le).symm
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by linarith only [uOne])
        (by linarith only [uOne]) powerNonpos

/-- The explicit (n^{-2}(log(n+2))^{-1/β}) width floor of §2.3,
with the β-dependent coefficient displayed. -/
theorem sharpEligible_lower_log {β σ : ℝ} {n h : ℕ}
    (βPositive : 0 < β) (nPositive : 0 < n) (allowed : SharpEligible β n h σ) :
    ((Real.exp (-2) * startLogConstant β) * (Real.log ((n : ℝ) + 2)) ^ (-1 / β)) /
        (n : ℝ) ^ 2 ≤ σ := by
  calc
    _ ≤ Real.exp (-2) * sharpStart β n / (n : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (sharpStart_lower_log βPositive nPositive) (Real.exp_nonneg _)
    _ ≤ _ := sharpEligible_uniform_lower nPositive allowed

end KiwiLean.R189.SharpRadiusBudget
