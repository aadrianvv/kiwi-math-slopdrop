import KiwiLean.R189.IntermediateScaleGaussian
import KiwiLean.R189.WindingMassComparison

/-!
# R189 small peels: keep the covolume in the Gaussian grid

SMALL-PEELS.md §1.2, lines 108–143. Log-convexity and the actual
Poisson endpoint give a chord with both determinant factors intact.
Only the literal cap σ≤2⁻¹³ is used, not the older σ≤1/h.
The first-grid instance supplies the genuine sharp high-energy tail.
-/

noncomputable section

open MeasureTheory Module
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.GaussianMoment KiwiLean.R189.IntermediateScaleGaussian
open KiwiLean.R189.WindingMassComparison

namespace KiwiLean.R189.SharpDyadicGrid

/-- The literal base-2 logarithm in the chosen grid's endpoint count. -/
def gridLog (σ : ℝ) : ℝ := Real.log (1 / σ) / Real.log 2

theorem gridLog_mul_log_two (σ : ℝ) : gridLog σ * Real.log 2 = -Real.log σ := by
  have logTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold gridLog
  rw [div_mul_cancel₀ _ logTwoPos.ne', one_div, Real.log_inv]

theorem grid_count_bounds {σ : ℝ} (σPositive : 0 < σ) (σCap : σ ≤ 1 / 8192) :
    13 ≤ gridLog σ ∧ 4 * gridLog σ ≤ (scaleCount σ : ℝ) ∧
      (scaleCount σ : ℝ) < 4 * gridLog σ + 1 := by
  have logTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have logCap : Real.log σ ≤ -(13 * Real.log 2) := by
    calc
      _ ≤ Real.log (((2 : ℝ) ^ (13 : ℕ))⁻¹) :=
        Real.log_le_log σPositive (σCap.trans_eq (by norm_num))
      _ = _ := by rw [Real.log_inv, Real.log_pow]; norm_num
  have ellLower : 13 ≤ gridLog σ := by
    apply (mul_le_mul_iff_left₀ logTwoPos).mp
    rw [gridLog_mul_log_two]
    linarith only [logCap]
  exact ⟨ellLower, Nat.le_ceil _,
    Nat.ceil_lt_add_one (by linarith only [ellLower] : 0 ≤ 4 * gridLog σ)⟩

/-- The terminal width is at least 1/σ and pays at most the
source's 0.51 slope per grid step, before the covolume term. -/
theorem grid_terminal_bounds {σ : ℝ} (σPositive : 0 < σ) (σCap : σ ≤ 1 / 8192) :
    (dyadicWidth σ (scaleCount σ))⁻¹ ≤ σ ∧
    Real.log (dyadicWidth σ (scaleCount σ)) ≤
      (51 / 100 : ℝ) * ((scaleCount σ : ℝ) / 2 * Real.log 2) := by
  let M := scaleCount σ
  have count := grid_count_bounds σPositive σCap
  have logTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have terminalPos := dyadicWidth_pos σPositive M
  have inverseσLe : 1 / σ ≤ dyadicWidth σ M := by
    apply (Real.log_le_log_iff (one_div_pos.mpr σPositive) terminalPos).mp
    rw [one_div, Real.log_inv, log_dyadicWidth σPositive]
    have scaled := mul_le_mul_of_nonneg_right count.2.1 logTwoPos.le
    rw [mul_assoc, gridLog_mul_log_two] at scaled
    linarith only [scaled]
  refine ⟨by simpa only [one_div, inv_inv] using
    (inv_anti₀ (one_div_pos.mpr σPositive) inverseσLe), ?_⟩
  rw [log_dyadicWidth σPositive]
  have countLower : (52 : ℝ) ≤ (scaleCount σ : ℝ) := by linarith only [count.1, count.2.1]
  have slope : (49 / 200 : ℝ) * (scaleCount σ : ℝ) ≤ gridLog σ := by
    linarith only [count.2.2, countLower]
  have scaled := mul_le_mul_of_nonneg_right slope logTwoPos.le
  rw [gridLog_mul_log_two] at scaled
  linarith only [scaled]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Exact logarithmic interpolation, including the term −log(det L). -/
theorem grid_log_bound (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {σ : ℝ} (σPositive : 0 < σ) (σCap : σ ≤ 1 / 8192)
    (massL : theta L σ 0 ≤ 2) (massDual : theta (integralDual L) σ 0 ≤ 2)
    {j : ℕ} (jLe : j ≤ scaleCount σ) :
    Real.log (theta L (dyadicWidth σ j) 0) ≤ Real.log 2 +
      ((j : ℝ) / (scaleCount σ : ℝ)) *
        ((Module.finrank ℝ E : ℝ) * Real.log (dyadicWidth σ (scaleCount σ)) -
          Real.log (ZLattice.covolume L)) := by
  let M := scaleCount σ
  let R := dyadicWidth σ M
  let D := ZLattice.covolume L
  let H := (Module.finrank ℝ E : ℝ)
  let f := fun i => Real.log (theta L (dyadicWidth σ i) 0)
  have count := grid_count_bounds σPositive σCap
  have mPos : (0 : ℝ) < (M : ℝ) := by
    change (0 : ℝ) < (scaleCount σ : ℝ)
    linarith only [count.1, count.2.1]
  have rPos : 0 < R := dyadicWidth_pos σPositive M
  have dPos : 0 < D := ZLattice.covolume_pos L volume
  let : DiscreteTopology (integralDual L) := integralDual_discrete L
  have invLe : R⁻¹ ≤ σ := (grid_terminal_bounds σPositive σCap).1
  have reciprocalMass := (theta_mono_width (integralDual L) (inv_pos.mpr rPos) invLe).trans massDual
  have terminalMass : theta L R 0 ≤ (R ^ Module.finrank ℝ E / D) * 2 := by
    rw [gaussian_poisson_eq_one L rPos]
    exact mul_le_mul_of_nonneg_left reciprocalMass
      (div_nonneg (pow_nonneg rPos.le _) dPos.le)
  have initialLog : f 0 ≤ Real.log 2 := by
    have first : dyadicWidth σ 0 = σ := by simp [dyadicWidth]
    change Real.log (theta L (dyadicWidth σ 0) 0) ≤ _
    rw [first]
    exact Real.log_le_log (zero_lt_one.trans_le (one_le_theta L σPositive)) massL
  have terminalLog : f M ≤ Real.log 2 + (H * Real.log R - Real.log D) := by
    calc
      _ ≤ Real.log ((R ^ Module.finrank ℝ E / D) * 2) :=
        Real.log_le_log (zero_lt_one.trans_le (one_le_theta L rPos)) terminalMass
      _ = _ := by
        rw [Real.log_mul (div_ne_zero (pow_ne_zero _ rPos.ne') dPos.ne')
          (by norm_num : (2 : ℝ) ≠ 0),
          Real.log_div (pow_ne_zero _ rPos.ne') dPos.ne', Real.log_pow]
        ring
  have jRealLe : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast jLe
  have chord := convex_nat_sequence_chord f (log_theta_dyadic_convex L σPositive) jLe
  change f j ≤ Real.log 2 + ((j : ℝ) / (M : ℝ)) * (H * Real.log R - Real.log D)
  apply (mul_le_mul_iff_right₀ mPos).mp
  calc
    _ ≤ ((M : ℝ) - (j : ℝ)) * f 0 + (j : ℝ) * f M := chord
    _ ≤ ((M : ℝ) - (j : ℝ)) * Real.log 2 +
        (j : ℝ) * (Real.log 2 + (H * Real.log R - Real.log D)) :=
      add_le_add (mul_le_mul_of_nonneg_left initialLog (sub_nonneg.mpr jRealLe))
        (mul_le_mul_of_nonneg_left terminalLog (Nat.cast_nonneg _))
    _ = _ := by field_simp [mPos.ne']; ring

/-- Exact interpolation exponent p, with D used literally. Applying
this result to the integral dual substitutes D⁻¹ and gives q. -/
def gridExponent (h : ℕ) (σ D : ℝ) : ℝ :=
  (h : ℝ) * (1 - 2 * gridLog σ / (scaleCount σ : ℝ)) -
    (2 / (scaleCount σ : ℝ)) * (Real.log D / Real.log 2)

theorem grid_exponent_identity {σ D : ℝ} {h : ℕ} (σPositive : 0 < σ)
    (σCap : σ ≤ 1 / 8192) (j : ℕ) :
    ((j : ℝ) / (scaleCount σ : ℝ)) *
        ((h : ℝ) * Real.log (dyadicWidth σ (scaleCount σ)) - Real.log D) =
      gridExponent h σ D * ((j : ℝ) / 2 * Real.log 2) := by
  have count := grid_count_bounds σPositive σCap
  have mPos : (0 : ℝ) < (scaleCount σ : ℝ) := by linarith only [count.1, count.2.1]
  have logTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have logSigma : Real.log σ = -(gridLog σ * Real.log 2) := by
    linarith only [gridLog_mul_log_two σ]
  rw [log_dyadicWidth σPositive, logSigma]
  unfold gridExponent
  field_simp [mPos.ne', logTwoPos.ne']
  ring

/-- Exponentiate the actual chord, preserving the factor 2 and the
literal p, not a covolume-independent relaxation. -/
theorem theta_grid_exponent_le (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {σ : ℝ} (σPositive : 0 < σ) (σCap : σ ≤ 1 / 8192)
    (massL : theta L σ 0 ≤ 2) (massDual : theta (integralDual L) σ 0 ≤ 2)
    {j : ℕ} (jLe : j ≤ scaleCount σ) :
    theta L (dyadicWidth σ j) 0 ≤ 2 *
      (((2 : ℝ) ^ ((j : ℝ) / 2)) ^ gridExponent (Module.finrank ℝ E) σ (ZLattice.covolume L)) := by
  have positive := zero_lt_one.trans_le (one_le_theta L (dyadicWidth_pos σPositive j))
  have logLe := grid_log_bound L σPositive σCap massL massDual jLe
  rw [grid_exponent_identity σPositive σCap j] at logLe
  apply ((Real.log_le_iff_le_exp positive).mp logLe).trans_eq
  rw [Real.exp_add, Real.exp_log (by norm_num), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 2
  ring

/-- Equation (6) within the sharp cap, with the same constant 20. -/
theorem theta_grid_small_constant_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    {σ : ℝ} (σPositive : 0 < σ) (σCap : σ ≤ 1 / 8192)
    (covolumeLower : (1 / 10 : ℝ) ≤ ZLattice.covolume L)
    (massL : theta L σ 0 ≤ 2) (massDual : theta (integralDual L) σ 0 ≤ 2)
    {j : ℕ} (jLe : j ≤ scaleCount σ) :
    theta L (dyadicWidth σ j) 0 ≤
      20 * Real.exp ((51 / 100 : ℝ) * (Module.finrank ℝ E : ℝ) *
        ((j : ℝ) / 2 * Real.log 2)) := by
  let M := scaleCount σ
  let R := dyadicWidth σ M
  let D := ZLattice.covolume L
  let H := (Module.finrank ℝ E : ℝ)
  have hNonneg : 0 ≤ H := Nat.cast_nonneg _
  have dPos : 0 < D := ZLattice.covolume_pos L volume
  have count := grid_count_bounds σPositive σCap
  have mPos : (0 : ℝ) < (M : ℝ) := by
    change (0 : ℝ) < (scaleCount σ : ℝ)
    linarith only [count.1, count.2.1]
  have alphaNonneg : 0 ≤ (j : ℝ) / (M : ℝ) := by positivity
  have alphaLe : (j : ℝ) / (M : ℝ) ≤ 1 :=
    (div_le_one₀ mPos).mpr (by exact_mod_cast jLe)
  have logD : -Real.log D ≤ Real.log 10 := by
    have raw := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 10) covolumeLower
    rw [one_div, Real.log_inv] at raw
    linarith only [raw]
  have logTenNonneg : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  have large : Real.log R ≤ (51 / 100 : ℝ) * ((M : ℝ) / 2 * Real.log 2) :=
    (grid_terminal_bounds σPositive σCap).2
  have logLe : Real.log (theta L (dyadicWidth σ j) 0) ≤
      Real.log 20 + (51 / 100 : ℝ) * H * ((j : ℝ) / 2 * Real.log 2) := by
    calc
      _ ≤ Real.log 2 + ((j : ℝ) / (M : ℝ)) * (H * Real.log R - Real.log D) :=
        grid_log_bound L σPositive σCap massL massDual jLe
      _ ≤ Real.log 2 + ((j : ℝ) / (M : ℝ)) *
            (H * ((51 / 100 : ℝ) * ((M : ℝ) / 2 * Real.log 2)) + Real.log 10) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left large hNonneg) logD) alphaNonneg)
      _ = Real.log 2 + (51 / 100 : ℝ) * H * ((j : ℝ) / 2 * Real.log 2) +
           ((j : ℝ) / (M : ℝ)) * Real.log 10 := by field_simp [mPos.ne']; ring
      _ ≤ Real.log 2 + (51 / 100 : ℝ) * H * ((j : ℝ) / 2 * Real.log 2) + Real.log 10 :=
        add_le_add le_rfl (by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right alphaLe logTenNonneg)
      _ = _ := by
        rw [show (20 : ℝ) = 2 * 10 by norm_num,
          Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (10 : ℝ) ≠ 0)]
        ring
  have positive := zero_lt_one.trans_le (one_le_theta L (dyadicWidth_pos σPositive j))
  exact ((Real.log_le_iff_le_exp positive).mp logLe).trans_eq
    (by rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 20)])

/-- The actual width √2σ, used by the sharp central high spectrum. -/
theorem theta_first_grid_le (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {σ : ℝ} (σPositive : 0 < σ) (σCap : σ ≤ 1 / 8192)
    (covolumeLower : (1 / 10 : ℝ) ≤ ZLattice.covolume L)
    (massL : theta L σ 0 ≤ 2) (massDual : theta (integralDual L) σ 0 ≤ 2) :
    theta L (Real.sqrt 2 * σ) 0 ≤
      20 * Real.exp ((51 / 200 : ℝ) * (Module.finrank ℝ E : ℝ) * Real.log 2) := by
  have count := grid_count_bounds σPositive σCap
  have first : 1 ≤ scaleCount σ := by
    have : (1 : ℝ) ≤ (scaleCount σ : ℝ) := by linarith only [count.1, count.2.1]
    exact_mod_cast this
  have rootWidth : dyadicWidth σ 1 = Real.sqrt 2 * σ := by
    change dyadicWidth σ (0 + 1) = _
    rw [dyadicWidth_succ]
    simp [dyadicWidth]
  rw [← rootWidth]
  calc
    _ ≤ 20 * Real.exp ((51 / 100 : ℝ) * (Module.finrank ℝ E : ℝ) *
        ((1 : ℕ) / 2 * Real.log 2)) :=
      theta_grid_small_constant_le L σPositive σCap covolumeLower massL massDual first
    _ = _ := by push_cast; congr 2; ring

end KiwiLean.R189.SharpDyadicGrid
