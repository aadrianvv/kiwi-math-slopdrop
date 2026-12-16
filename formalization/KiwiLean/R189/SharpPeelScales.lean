import KiwiLean.R189.SecondPeelScales
import KiwiLean.R189.GaussianMoment
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# R189 small peels: exact scales and width admissibility

This is the scalar part of SMALL-PEELS §§2.1–2.2. The initialization
accepts the two literal reverse-Minkowski mass estimates as hypotheses;
it does not manufacture those estimates. For the matched pair use
B = 32σ^(-1-β), then multiply σ by exp(-2/h). The genuine shell
and determinant bounds give B/4 ≤ B' ≤ 5B, which becomes the required
normalized interval [4,200] at the new width.
-/

noncomputable section

open Module
open KiwiLean.R189.WindingShellCore KiwiLean.R189.WindingContractionArithmetic
open KiwiLean.R189.SecondPeelScales KiwiLean.R189.MatchedProjection
open KiwiLean.R189.GaussianMoment KiwiLean.R189.LatticeGaussianPoisson

namespace KiwiLean.R189.SharpPeelScales

/-- The cap on the working Gaussian width at rank h. -/
def sharpCap (β : ℝ) (h : ℕ) : ℝ :=
  min (1 / (2 : ℝ) ^ 13) (Real.log ((h : ℝ) + 2) ^ (-1 / β))

/-- Common start for every normalized factor, at the total rank n. -/
def sharpStart (β : ℝ) (n : ℕ) : ℝ :=
  min (1 / (2 : ℝ) ^ 13) ((10 * (Real.log ((n : ℝ) + 2) + 2)) ^ (-1 / β))

/-- The actual radius, not the reciprocal parameter t, in RS24. -/
def reverseMinkowskiRadius (r : ℕ) : ℝ := 1 / (10 * (Real.log (r : ℝ) + 2))

/-- One exact sharp peel shrinks the radius by exp(-2/h). -/
def nextRadius (h : ℕ) (σ : ℝ) : ℝ := σ * Real.exp (-(2 / (h : ℝ)))

/-- The width for the first sampling law of a sharp matched pair. -/
def sharpFirstWidth (β σ : ℝ) : ℝ := 32 * σ ^ (-1 - β)

private theorem log_rank_add_two_pos (h : ℕ) : 0 < Real.log ((h : ℝ) + 2) :=
  Real.log_pos (by linarith only [Nat.cast_nonneg (α := ℝ) h])

private theorem ten_log_rank_add_two_one_le (h : ℕ) : 1 ≤ 10 * (Real.log ((h : ℝ) + 2) + 2) := by
  linarith only [log_rank_add_two_pos h]

theorem sharpStart_pos (β : ℝ) (n : ℕ) : 0 < sharpStart β n :=
  lt_min (by norm_num) (Real.rpow_pos_of_pos (by linarith only [ten_log_rank_add_two_one_le n]) _)

/-- A decrease in rank only relaxes the sharp cap. -/
theorem sharpCap_antitone {β : ℝ} (βPositive : 0 < β) {k h : ℕ} (ranks : k ≤ h) :
    sharpCap β h ≤ sharpCap β k := by
  have logOrder : Real.log ((k : ℝ) + 2) ≤ Real.log ((h : ℝ) + 2) :=
    Real.log_le_log (by positivity) (add_le_add_left (by exact_mod_cast ranks : (k : ℝ) ≤ (h : ℝ)) 2)
  unfold sharpCap
  exact min_le_min le_rfl
    (Real.rpow_le_rpow_of_nonpos (log_rank_add_two_pos k) logOrder
      (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) βPositive.le))

theorem sharpStart_le_cap {β : ℝ} (βPositive : 0 < β) {r n : ℕ} (ranks : r ≤ n) :
    sharpStart β n ≤ sharpCap β r := by
  have logOrder : Real.log ((r : ℝ) + 2) ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by positivity) (add_le_add_left (by exact_mod_cast ranks : (r : ℝ) ≤ (n : ℝ)) 2)
  have compare : Real.log ((r : ℝ) + 2) ≤ 10 * (Real.log ((n : ℝ) + 2) + 2) := by
    linarith only [logOrder, log_rank_add_two_pos n]
  unfold sharpStart sharpCap
  exact min_le_min le_rfl
    (Real.rpow_le_rpow_of_nonpos (log_rank_add_two_pos r) compare
      (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) βPositive.le))

/-- The actual start is no wider than the radius at which the
reverse-Minkowski estimates are supplied. -/
theorem sharpStart_le_reverseMinkowskiRadius {β : ℝ} (βPositive : 0 < β) (βLe : β ≤ 1)
    {r n : ℕ} (rPositive : 0 < r) (ranks : r ≤ n) :
    sharpStart β n ≤ reverseMinkowskiRadius r := by
  let N := 10 * (Real.log ((n : ℝ) + 2) + 2)
  let R := 10 * (Real.log (r : ℝ) + 2)
  have RPositive : 0 < R := by dsimp only [R]; linarith only [Real.log_natCast_nonneg r]
  have RLe : R ≤ N := by
    have order : (r : ℝ) ≤ (n : ℝ) + 2 := by
      linarith only [(show (r : ℝ) ≤ (n : ℝ) by exact_mod_cast ranks)]
    have logOrder := Real.log_le_log (by exact_mod_cast rPositive : (0 : ℝ) < r) order
    dsimp only [R, N]
    linarith only [logOrder]
  have exponent : -1 / β ≤ (-1 : ℝ) := (div_le_iff₀ βPositive).mpr (by linarith only [βLe])
  calc
    _ ≤ N ^ (-1 / β) := min_le_right _ _
    _ ≤ N ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (ten_log_rank_add_two_one_le n) exponent
    _ = 1 / N := by rw [Real.rpow_neg_one, one_div]
    _ ≤ _ := one_div_le_one_div_of_le RPositive RLe

/-- Conditional sharp initialization: the two real masses at the
external supplier's radius give the correct two masses at the
literal common start. No extra stability axiom is used. -/
theorem initialize_sharp_masses {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {β : ℝ} (βPositive : 0 < β) (βLe : β ≤ 1 / 10) (n : ℕ)
    (rPositive : 0 < finrank ℝ E) (ranks : finrank ℝ E ≤ n)
    (primal : theta L (reverseMinkowskiRadius (finrank ℝ E)) 0 ≤ 3 / 2)
    (dual : theta (integralDual L) (reverseMinkowskiRadius (finrank ℝ E)) 0 ≤ 3 / 2) :
    theta L (sharpStart β n) 0 ≤ 2 ∧ theta (integralDual L) (sharpStart β n) 0 ≤ 2 := by
  let := integralDual_discrete L
  have startLe := sharpStart_le_reverseMinkowskiRadius βPositive (by linarith only [βLe]) rPositive ranks
  have startPos := sharpStart_pos β n
  exact ⟨((theta_mono_width L startPos startLe).trans primal).trans (by norm_num),
    ((theta_mono_width (integralDual L) startPos startLe).trans dual).trans (by norm_num)⟩

theorem nextRadius_pos {h : ℕ} {σ : ℝ} (σPositive : 0 < σ) : 0 < nextRadius h σ :=
  mul_pos σPositive (Real.exp_pos _)

theorem nextRadius_le (h : ℕ) {σ : ℝ} (σNonneg : 0 ≤ σ) : nextRadius h σ ≤ σ := by
  unfold nextRadius
  have eLe : Real.exp (-(2 / (h : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (by norm_num) (Nat.cast_nonneg h)))
  exact (mul_le_mul_of_nonneg_left eLe σNonneg).trans_eq (mul_one _)

/-- When a quotient lowers rank, the cap remains valid at the
shrunk width, including after each half of a matched pair. -/
theorem nextRadius_le_cap {β σ : ℝ} (βPositive : 0 < β) (σPositive : 0 < σ)
    {k h : ℕ} (ranks : k ≤ h) (cap : σ ≤ sharpCap β h) : nextRadius h σ ≤ sharpCap β k :=
  ((nextRadius_le h σPositive.le).trans cap).trans (sharpCap_antitone βPositive ranks)

theorem sharpFirstWidth_pos (β : ℝ) {σ : ℝ} (σPositive : 0 < σ) :
    0 < sharpFirstWidth β σ :=
  mul_pos (by norm_num) (Real.rpow_pos_of_pos σPositive _)

theorem sharpFirstWidth_in_band (β : ℝ) {σ : ℝ} (σPositive : 0 < σ) :
    4 * σ ^ (-1 - β) ≤ sharpFirstWidth β σ ∧ sharpFirstWidth β σ ≤ 200 * σ ^ (-1 - β) :=
  ⟨mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_pos_of_pos σPositive _).le,
    mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_pos_of_pos σPositive _).le⟩

private theorem sharp_width_times_new_power (β : ℝ) (h : ℕ) {σ : ℝ} (σPositive : 0 < σ) :
    sharpFirstWidth β σ * nextRadius h σ ^ (1 + β) =
      32 * Real.exp (-(2 * (1 + β) / (h : ℝ))) := by
  have reciprocal : σ ^ (-1 - β) * σ ^ (1 + β) = 1 := by
    rw [← Real.rpow_add σPositive, show -1 - β + (1 + β) = 0 by ring, Real.rpow_zero]
  have composition : nextRadius h σ ^ (1 + β) =
      σ ^ (1 + β) * Real.exp (-(2 * (1 + β) / (h : ℝ))) := by
    unfold nextRadius
    rw [Real.mul_rpow σPositive.le (Real.exp_nonneg _), ← Real.exp_mul]
    congr 2
    ring
  unfold sharpFirstWidth
  rw [composition, ← mul_assoc, mul_assoc 32, reciprocal, mul_one]

/-- The exact width conditions needed for the second application of
the sharp peeling lemma. The first shell need not be central. -/
theorem sharp_second_width_in_band {β σ a D : ℝ} {h : ℕ}
    (βPositive : 0 < β) (βLe : β ≤ 1 / 10) (σPositive : 0 < σ) (rank : 4 ≤ h)
    (Dlo : 1 / 2 ≤ D) (Dhi : D ≤ 2)
    (lo : shellRadius h (sharpFirstWidth β σ) / 2 ≤ a)
    (hi : a ≤ 2 * shellRadius h (sharpFirstWidth β σ)) :
    4 * nextRadius h σ ^ (-1 - β) ≤ secondWidth h a D ∧
      secondWidth h a D ≤ 200 * nextRadius h σ ^ (-1 - β) := by
  let B := sharpFirstWidth β σ
  let s := nextRadius h σ
  have hFour : (4 : ℝ) ≤ (h : ℝ) := by exact_mod_cast rank
  have hPositive : 0 < (h : ℝ) := by linarith only [hFour]
  have sPositive : 0 < s := nextRadius_pos σPositive
  have powerPositive : 0 < s ^ (1 + β) := Real.rpow_pos_of_pos sPositive _
  obtain ⟨widthLo, widthHi⟩ := secondWidth_bounds (show 3 ≤ h by omega)
    (sharpFirstWidth_pos β σPositive) Dlo Dhi lo hi
  have expLower : (1 / 2 : ℝ) ≤ Real.exp (-(2 * (1 + β) / (h : ℝ))) := by
    have magnitude : 2 * (1 + β) / (h : ℝ) ≤ 11 / 20 := (div_le_iff₀ hPositive).mpr (by
      linarith only [βLe, hFour])
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2), Real.exp_le_exp,
      Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0), Real.log_one, zero_sub]
    linarith only [magnitude, Real.log_two_gt_d9]
  have expUpper : Real.exp (-(2 * (1 + β) / (h : ℝ))) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg (by norm_num) (by linarith only [βPositive])) hPositive.le)
  have low : 4 ≤ secondWidth h a D * s ^ (1 + β) := by
    calc
      _ ≤ 8 * Real.exp (-(2 * (1 + β) / (h : ℝ))) := by linarith only [expLower]
      _ = (B / 4) * s ^ (1 + β) := by
        rw [show (B / 4) * s ^ (1 + β) = (B * s ^ (1 + β)) / 4 by ring,
          show B * s ^ (1 + β) = _ from sharp_width_times_new_power β h σPositive]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right widthLo powerPositive.le
  have high : secondWidth h a D * s ^ (1 + β) ≤ 200 := by
    calc
      _ ≤ (5 * B) * s ^ (1 + β) := mul_le_mul_of_nonneg_right widthHi powerPositive.le
      _ = 160 * Real.exp (-(2 * (1 + β) / (h : ℝ))) := by
        rw [mul_assoc, show B * s ^ (1 + β) = _ from sharp_width_times_new_power β h σPositive]
        ring
      _ ≤ _ := by linarith only [expUpper]
  have inversePower : s ^ (-1 - β) = (s ^ (1 + β))⁻¹ := by
    rw [show -1 - β = -(1 + β) by ring, Real.rpow_neg sPositive.le]
  change 4 * s ^ (-1 - β) ≤ secondWidth h a D ∧ secondWidth h a D ≤ 200 * s ^ (-1 - β)
  rw [inversePower]
  exact ⟨(mul_inv_le_iff₀ powerPositive).mpr low, (le_mul_inv_iff₀ powerPositive).mpr high⟩

/-- The intermediate dual determinant is safely above the absolute
1/10 gate in the sharp peeling lemma. -/
theorem sharp_intermediate_dual_det_lower {β σ a D : ℝ} {h : ℕ}
    (βPositive : 0 < β) (σPositive : 0 < σ) (σLe : σ ≤ 1) (rank : 4 ≤ h)
    (Dlo : 1 / 2 ≤ D) (Dhi : D ≤ 2)
    (lo : shellRadius h (sharpFirstWidth β σ) / 2 ≤ a) : 1 / 10 < a / D := by
  have hFour : (4 : ℝ) ≤ (h : ℝ) := by exact_mod_cast rank
  have basePower : 1 ≤ σ ^ (-1 - β) := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos σPositive σLe
      (show -1 - β ≤ 0 by linarith only [βPositive])
  have widthLower : 32 ≤ sharpFirstWidth β σ := by unfold sharpFirstWidth; linarith only [basePower]
  have radiusLower : 1 / 2 ≤ peelRadius (h : ℝ) := by
    unfold peelRadius
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mpr
    nlinarith only [hFour, Real.pi_lt_four]
  have shellLower : 16 ≤ shellRadius h (sharpFirstWidth β σ) := by
    unfold shellRadius
    have scaled := mul_le_mul widthLower radiusLower (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (sharpFirstWidth_pos β σPositive).le
    linarith only [scaled]
  apply (lt_div_iff₀ (by linarith only [Dlo] : 0 < D)).mpr
  linarith only [Dhi, lo, shellLower]

end KiwiLean.R189.SharpPeelScales
