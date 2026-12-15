import KiwiLean.R189.SharpDyadicGrid
import KiwiLean.R189.MatchedZeroLayer

/-!
# R189 small peels: the paired determinant exponents

SMALL-PEELS.md §1.2, lines 108–135. The actual reciprocal covolume
makes the determinant term change sign, so p and q sum without
a determinant penalty. Replacing p by p₊ costs at most 2/M.
-/

noncomputable section

open MeasureTheory Module
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.GaussianMoment KiwiLean.R189.WindingMassComparison
open KiwiLean.R189.IntermediateScaleGaussian KiwiLean.R189.SharpDyadicGrid
open KiwiLean.R189.PrimitiveDualLayers KiwiLean.R189.MatchedZeroLayer

namespace KiwiLean.R189.SharpPairedGrid

def dualGridExponent (h : ℕ) (σ D : ℝ) : ℝ :=
  (h : ℝ) * (1 - 2 * gridLog σ / (scaleCount σ : ℝ)) +
    (2 / (scaleCount σ : ℝ)) * (Real.log D / Real.log 2)

theorem gridExponent_inv (h : ℕ) (σ D : ℝ) :
    gridExponent h σ D⁻¹ = dualGridExponent h σ D := by
  unfold gridExponent dualGridExponent
  rw [Real.log_inv]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The two actual grid estimates, with the opposite signs of log D. -/
theorem theta_paired_grid_le (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {σ : ℝ} (σPositive : 0 < σ) (σCap : σ ≤ 1 / 8192)
    (massL : theta L σ 0 ≤ 2) (massDual : theta (integralDual L) σ 0 ≤ 2)
    {j : ℕ} (jLe : j ≤ scaleCount σ) :
    let H := Module.finrank ℝ E
    let D := ZLattice.covolume L
    let Y := (2 : ℝ) ^ ((j : ℝ) / 2)
    theta L (dyadicWidth σ j) 0 ≤ 2 * Y ^ gridExponent H σ D ∧
      theta (integralDual L) (dyadicWidth σ j) 0 ≤ 2 * Y ^ dualGridExponent H σ D := by
  intro H D Y
  let : DiscreteTopology (integralDual L) := integralDual_discrete L
  let : IsZLattice ℝ (integralDual L) := integralDual_isZLattice L
  have doubleMass : theta (integralDual (integralDual L)) σ 0 ≤ 2 := by
    rwa [integralDual_integralDual L]
  have dual := theta_grid_exponent_le (integralDual L) σPositive σCap massDual doubleMass jLe
  rw [integralDual_covolume_eq_inv L, gridExponent_inv] at dual
  exact ⟨theta_grid_exponent_le L σPositive σCap massL massDual jLe, dual⟩

/-- Actual upper determinant bound from Poisson and the assumed initial
dual mass, using the origin in the reciprocal-width primal mass. -/
theorem covolume_le_two_div_width_pow (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {σ : ℝ}
    (σPositive : 0 < σ) (massDual : theta (integralDual L) σ 0 ≤ 2) :
    ZLattice.covolume L ≤ 2 / σ ^ Module.finrank ℝ E := by
  let D := ZLattice.covolume L
  let h := Module.finrank ℝ E
  have dPos : 0 < D := ZLattice.covolume_pos L volume
  have invPos := inv_pos.mpr σPositive
  have poisson := gaussian_poisson_eq_one L invPos
  rw [inv_inv] at poisson
  calc
    _ ≤ D * theta L σ⁻¹ 0 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_theta L invPos) dPos.le
    _ = σ⁻¹ ^ h * theta (integralDual L) σ 0 := by
      rw [poisson]
      change D * (σ⁻¹ ^ h / D * theta (integralDual L) σ 0) = _
      field_simp [dPos.ne']
    _ ≤ σ⁻¹ ^ h * 2 :=
      mul_le_mul_of_nonneg_left massDual (pow_nonneg invPos.le _)
    _ = _ := by rw [inv_pow, div_eq_mul_inv, mul_comm]

/-- Literal bookkeeping for p, q and p₊, shared by both outside ranges. -/
structure Exponents (h : ℕ) (σ D : ℝ) : Prop where
  pLower : -2 / (scaleCount σ : ℝ) ≤ gridExponent h σ D
  qLower : (49 / 100 : ℝ) * (h : ℝ) ≤ dualGridExponent h σ D
  pairBudget : max (gridExponent h σ D) 0 + dualGridExponent h σ D - (h : ℝ) ≤
    ((h : ℝ) + 2) / (scaleCount σ : ℝ)
  pUpper : max (gridExponent h σ D) 0 ≤ (h : ℝ) + 1
  qUpper : dualGridExponent h σ D ≤ (h : ℝ) + 1

theorem exponent_bounds {h : ℕ} (rankLarge : 8192 ≤ h) {σ D : ℝ}
    (σPositive : 0 < σ) (σCap : σ ≤ 1 / 8192)
    (detLower : (1 / 10 : ℝ) ≤ D) (detUpper : D ≤ 2 / σ ^ h) :
    Exponents h σ D := by
  let H := (h : ℝ)
  let M := (scaleCount σ : ℝ)
  let ell := gridLog σ
  let v := Real.log D / Real.log 2
  let p := gridExponent h σ D
  let q := dualGridExponent h σ D
  have hLarge : (8192 : ℝ) ≤ H := by
    change (8192 : ℝ) ≤ (h : ℝ)
    exact_mod_cast rankLarge
  have hNonnegative : 0 ≤ H := Nat.cast_nonneg _
  have grid := grid_count_bounds σPositive σCap
  have ellPos : 0 < ell := by linarith only [grid.1]
  have mLarge : 52 ≤ M := by linarith only [grid.1, grid.2.1]
  have mPos : 0 < M := by linarith only [mLarge]
  have MLo : 0 ≤ M - 4 * ell := by linarith only [grid.2.1]
  have MHi : M - 4 * ell ≤ 1 := by linarith only [grid.2.2]
  have logTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have dPos : 0 < D := (by norm_num : (0 : ℝ) < 1 / 10).trans_le detLower
  have vLo : -4 ≤ v := by
    apply (le_div_iff₀ logTwoPos).mpr
    have r := Real.log_le_log (by norm_num : (0 : ℝ) < ((2 : ℝ) ^ 4)⁻¹)
      ((by norm_num : ((2 : ℝ) ^ 4)⁻¹ ≤ 1 / 10).trans detLower)
    rw [Real.log_inv, Real.log_pow] at r
    norm_num at r
    linarith only [r]
  have vHi : v ≤ 1 + H * ell := by
    apply (div_le_iff₀ logTwoPos).mpr
    have r := Real.log_le_log dPos detUpper
    rw [Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero _ σPositive.ne'), Real.log_pow] at r
    calc
      _ ≤ Real.log 2 - H * Real.log σ := r
      _ = (1 + H * ell) * Real.log 2 := by
        calc
          _ = Real.log 2 + H * (ell * Real.log 2) := by
            rw [gridLog_mul_log_two σ]
            ring
          _ = _ := by ring
  have pm : p * M = H * (M - 2 * ell) - 2 * v := by
    change (H * (1 - 2 * ell / M) - (2 / M) * v) * M = _
    field_simp [mPos.ne']
  have qm : q * M = H * (M - 2 * ell) + 2 * v := by
    change (H * (1 - 2 * ell / M) + (2 / M) * v) * M = _
    field_simp [mPos.ne']
  have pMlow : -2 ≤ p * M := by
    rw [pm]
    nlinarith only [mul_nonneg hNonnegative MLo, vHi]
  have pLower : -2 / M ≤ p := by
    apply (mul_le_mul_iff_left₀ mPos).mp
    rwa [div_mul_cancel₀ _ mPos.ne']
  have qLower : (49 / 100 : ℝ) * H ≤ q := by
    apply (mul_le_mul_iff_left₀ mPos).mp
    rw [qm]
    have half : H * (M / 2) ≤ H * (M - 2 * ell) :=
      mul_le_mul_of_nonneg_left (by linarith only [MLo]) hNonnegative
    have large : (800 : ℝ) ≤ H * M := by
      calc
        _ ≤ (8192 : ℝ) * 52 := by norm_num
        _ ≤ _ := mul_le_mul hLarge mLarge (by norm_num) hNonnegative
    nlinarith only [half, large, vLo]
  have pUpper : max p 0 ≤ H + 1 := by
    apply max_le
    · apply (mul_le_mul_iff_left₀ mPos).mp
      rw [pm]
      nlinarith only [mul_nonneg hNonnegative ellPos.le, vLo, mLarge]
    · linarith only [hLarge]
  have qUpper : q ≤ H + 1 := by
    apply (mul_le_mul_iff_left₀ mPos).mp
    rw [qm]
    nlinarith only [vHi, mLarge]
  have sumBudget : (p + q - H) * M ≤ H := by
    calc
      _ = H * (M - 4 * ell) := by
        calc
          _ = p * M + q * M - H * M := by ring
          _ = _ := by rw [pm, qm]; ring
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left MHi hNonnegative
  have pairBudget : max p 0 + q - H ≤ (H + 2) / M := by
    apply (mul_le_mul_iff_left₀ mPos).mp
    rw [div_mul_cancel₀ _ mPos.ne']
    by_cases pos : 0 ≤ p
    · rw [max_eq_left pos]
      exact sumBudget.trans (by linarith)
    · rw [max_eq_right (le_of_not_ge pos)]
      nlinarith only [sumBudget, pMlow]
  exact ⟨pLower, qLower, pairBudget, pUpper, qUpper⟩

/-- The exact p and q budgets for the actual paired lattice masses. -/
theorem lattice_exponent_bounds (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (rankLarge : 8192 ≤ Module.finrank ℝ E) {σ : ℝ}
    (σPositive : 0 < σ) (σCap : σ ≤ 1 / 8192)
    (detLower : (1 / 10 : ℝ) ≤ ZLattice.covolume L)
    (massDual : theta (integralDual L) σ 0 ≤ 2) :
    Exponents (Module.finrank ℝ E) σ (ZLattice.covolume L) :=
  exponent_bounds rankLarge σPositive σCap detLower
    (covolume_le_two_div_width_pow L σPositive massDual)

end KiwiLean.R189.SharpPairedGrid
