import KiwiLean.R189.WindingContractionArithmetic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# R189 small peels: exact contraction budget

The main factor in SMALL-PEELS.md §1.4 has a small but strictly
positive deficit. Rather than invoking a formal big-O expansion, use
sqrt(1+x)≤1+x/2 and exp(-t)≤(1+t)⁻¹, with explicit margins.
The outer error remains an explicit input to the scalar reduction.
-/

noncomputable section

open KiwiLean.R189.WindingContractionArithmetic

namespace KiwiLean.R189.SharpContractionBudget

/-- The source's sharp central main expression, without error terms. -/
def sharpMain (H : ℝ) : ℝ :=
  Real.sqrt (H / (H - 2)) * (1 + (2 : ℝ) ^ (-(59 / 20 : ℝ) / H))

private theorem normalizerLe {H : ℝ} (hLarge : 8192 ≤ H) :
    Real.sqrt (H / (H - 2)) ≤ 1 + (1001 / 1000 : ℝ) / H := by
  have hPos : 0 < H := by linarith
  have prevPos : 0 < H - 2 := by linarith
  have square : Real.sqrt (H / (H - 2)) ≤ 1 + 1 / (H - 2) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [show H / (H - 2) = 1 + 2 / (H - 2) by field_simp [prevPos.ne']; ring]
    rw [div_eq_mul_inv 2, one_div]
    let t := (H - 2)⁻¹
    change 1 + 2 * t ≤ (1 + t) ^ 2
    calc
      _ ≤ (1 + 2 * t) + t ^ 2 := le_add_of_nonneg_right (sq_nonneg t)
      _ = _ := by ring
  have correction : 1 / (H - 2) ≤ (1001 / 1000 : ℝ) / H :=
    (div_le_div_iff₀ prevPos hPos).mpr (by linarith only [hLarge])
  exact square.trans (add_le_add le_rfl correction)

private theorem discountLe {H : ℝ} (hLarge : 8192 ≤ H) :
    (2 : ℝ) ^ (-(59 / 20 : ℝ) / H) ≤ 1 - (2043 / 1000 : ℝ) / H := by
  let a := (59 / 20 : ℝ) * Real.log 2
  let b : ℝ := 2043 / 1000
  have hPos : 0 < H := by linarith
  have aLower : (2044 / 1000 : ℝ) ≤ a := by dsimp only [a]; linarith only [Real.log_two_gt_d9]
  have aUpper : a ≤ (41 / 20 : ℝ) := by dsimp only [a]; linarith only [Real.log_two_lt_d9]
  have aPos : 0 < a := by linarith only [aLower]
  have denomPos : 0 < 1 + a / H := by positivity
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    show Real.log 2 * (-(59 / 20 : ℝ) / H) = -(a / H) by dsimp only [a]; ring,
    Real.exp_neg]
  calc
    _ ≤ (1 + a / H)⁻¹ := inv_anti₀ denomPos
      (by simpa only [add_comm] using Real.add_one_le_exp (a / H))
    _ ≤ 1 - b / H := by
      rw [← one_div]
      apply (div_le_iff₀ denomPos).mpr
      have margin : 1 / 1000 ≤ a - b := by dsimp only [b]; linarith only [aLower]
      have budget : 0 ≤ (a - b) * H - b * a := by
        have lower := mul_le_mul_of_nonneg_right margin hPos.le
        have upper := mul_le_mul_of_nonneg_left aUpper (by norm_num [b] : 0 ≤ b)
        apply sub_nonneg.mpr
        calc
          _ ≤ b * (41 / 20 : ℝ) := upper
          _ ≤ (1 / 1000 : ℝ) * (8192 : ℝ) := by norm_num [b]
          _ ≤ (1 / 1000 : ℝ) * H := mul_le_mul_of_nonneg_left hLarge (by norm_num)
          _ ≤ _ := lower
      have identity :
          (1 - b / H) * (1 + a / H) - 1 = ((a - b) * H - b * a) / H ^ 2 := by
        field_simp [hPos.ne']
        ring
      linarith only [identity, div_nonneg budget (sq_nonneg H)]

/-- A spare 0.041/H in the main expression before any correction. -/
theorem sharpMain_le {H : ℝ} (hLarge : 8192 ≤ H) :
    sharpMain H ≤ 2 - (41 / 1000 : ℝ) / H := by
  have hPos : 0 < H := by linarith
  unfold sharpMain
  calc
    _ ≤ (1 + (1001 / 1000 : ℝ) / H) * (2 - (2043 / 1000 : ℝ) / H) :=
      mul_le_mul (normalizerLe hLarge)
        (by linarith only [discountLe hLarge]) (by positivity) (by positivity)
    _ = 2 - (41 / 1000 : ℝ) / H - (1001 / 1000 : ℝ) * (2043 / 1000) / H ^ 2 := by ring
    _ ≤ _ := sub_le_self _ (by positivity)

/-- The numerical tail appearing in (212) fits a 0.001/H budget at
all H≥65536, using the already-checked sixth-order exponential bound. -/
theorem sharpCentralHighError_le {H : ℝ} (hLarge : 65536 ≤ H) :
    centralHighError H ≤ (1 / 1000 : ℝ) / H := by
  have hPos : 0 < H := by linarith
  have big : (40 * 720 * (50 : ℝ) ^ 6) ≤ (1 / 1000 : ℝ) * H ^ 4 := by
    calc
      _ ≤ (1 / 1000 : ℝ) * (65536 : ℝ) ^ 4 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) hLarge _) (by norm_num)
  unfold centralHighError
  rw [neg_div]
  calc
    _ ≤ H * (40 * (720 / (H / 50) ^ 6)) :=
      mul_le_mul (peelRadius_le_rank (by linarith))
        (mul_le_mul_of_nonneg_left (exp_neg_le_six (by positivity)) (by norm_num))
        (by positivity) hPos.le
    _ = (40 * 720 * (50 : ℝ) ^ 6) / H ^ 5 := by field_simp [hPos.ne']
    _ ≤ ((1 / 1000 : ℝ) * H ^ 4) / H ^ 5 := div_le_div_of_nonneg_right big (by positivity)
    _ = _ := by field_simp [hPos.ne']

/-- The exponential factor used by the central dual-mass bound is
at most (H+2)^(-2), whenever its argument is at least log(H+2). -/
theorem sharpDualError_le_inv_sq {H u : ℝ} (hLarge : 8192 ≤ H)
    (argLower : Real.log (H + 2) ≤ u) :
    (2 : ℝ) ^ (1 - 8 * u ^ 2) ≤ 1 / (H + 2) ^ 2 := by
  have yPos : 0 < H + 2 := by linarith
  let v := Real.log (H + 2)
  have vOne : 1 ≤ v := (Real.le_log_iff_exp_le yPos).mpr
    (by linarith only [Real.exp_one_lt_three, hLarge])
  have uOne : 1 ≤ u := vOne.trans argLower
  have uNonneg : 0 ≤ u := zero_le_one.trans uOne
  have expr : 1 - 8 * u ^ 2 ≤ -4 * u := by
    nlinarith only [mul_nonneg uNonneg (sub_nonneg.mpr uOne), uOne]
  have logLower := log_two_bounds.1
  have exponent : Real.log 2 * (1 - 8 * u ^ 2) ≤ -(2 * v) := by
    calc
      _ ≤ Real.log 2 * (-4 * u) := mul_le_mul_of_nonneg_left expr (by linarith only [logLower])
      _ = (-4 * u) * Real.log 2 := by ring
      _ ≤ (-4 * u) * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonpos_left logLower (by linarith only [uNonneg])
      _ ≤ _ := by linarith only [argLower]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ Real.exp (-(2 * v)) := Real.exp_le_exp.mpr exponent
    _ = _ := by
      rw [Real.exp_neg, show 2 * v = (2 : ℕ) * v by norm_num, Real.exp_nat_mul,
        show Real.exp v = H + 2 from Real.exp_log yPos, one_div]

/-- General explicit eventual budget for a fixed exponential error;
its prefactor and decay rate may depend on beta before this is used. -/
theorem exists_exponential_le_rank_budget {C κ δ : ℝ}
    (cNonneg : 0 ≤ C) (κPos : 0 < κ) (δPos : 0 < δ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ H : ℝ, R ≤ H → C * Real.exp (-(κ * H)) ≤ δ / H := by
  let b := 2 * C / κ ^ 2
  refine ⟨max 1 (b / δ), le_max_left _ _, ?_⟩
  intro H hLarge
  have hPos : 0 < H := zero_lt_one.trans_le ((le_max_left _ _).trans hLarge)
  have κHPos := mul_pos κPos hPos
  have series := Real.pow_div_factorial_le_exp (κ * H) κHPos.le 2
  norm_num [Nat.factorial] at series
  have expBound : Real.exp (-(κ * H)) ≤ 2 / (κ * H) ^ 2 := by
    rw [Real.exp_neg, ← inv_div]
    exact inv_anti₀ (by positivity) series
  have bLe : b ≤ δ * H := by
    have := (div_le_iff₀ δPos).mp ((le_max_right (1 : ℝ) (b / δ)).trans hLarge)
    linarith only [this]
  calc
    _ ≤ C * (2 / (κ * H) ^ 2) := mul_le_mul_of_nonneg_left expBound cNonneg
    _ = b / H ^ 2 := by dsimp only [b]; ring
    _ ≤ (δ * H) / H ^ 2 := div_le_div_of_nonneg_right bLe (by positivity)
    _ = _ := by field_simp [hPos.ne']

/-- Literal 1/(100H) contraction after explicit errors, keeping the
eventual outside bound separate from deterministic arithmetic. -/
theorem sharpMain_with_errors {H correction additive : ℝ} (hLarge : 8192 ≤ H)
    (correctionNonneg : 0 ≤ correction) (correctionLe : correction ≤ (1 / 100 : ℝ) / H)
    (additiveLe : additive ≤ (1 / 100 : ℝ) / H) :
    (1 + correction) * sharpMain H + additive ≤ 2 - (1 / 100 : ℝ) / H := by
  have hPos : 0 < H := by linarith
  have mainLe := sharpMain_le hLarge
  have mainLeTwo : sharpMain H ≤ 2 := mainLe.trans (sub_le_self _ (by positivity))
  calc
    _ = sharpMain H + correction * sharpMain H + additive := by ring
    _ ≤ (2 - (41 / 1000 : ℝ) / H) + correction * 2 + (1 / 100 : ℝ) / H :=
      add_le_add (add_le_add mainLe (mul_le_mul_of_nonneg_left mainLeTwo correctionNonneg)) additiveLe
    _ ≤ (2 - (41 / 1000 : ℝ) / H) + ((1 / 100 : ℝ) / H) * 2 + (1 / 100 : ℝ) / H :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right correctionLe (by norm_num))) le_rfl
    _ = 2 - (11 / 1000 : ℝ) / H := by ring
    _ ≤ _ := sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num) hPos.le) _

end KiwiLean.R189.SharpContractionBudget
