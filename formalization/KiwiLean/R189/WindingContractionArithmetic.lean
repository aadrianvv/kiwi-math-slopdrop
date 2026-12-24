import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A numerical budget for the winding contraction

The finite bounds from the central and outside chapters imply the strict
expectation bound in the R189 proof, §2.4, lines 264–272. This replaces
the asymptotic error notation by an explicit budget valid at h ≥ 8192.
-/

noncomputable section

namespace KiwiLean.R189.WindingContractionArithmetic

def peelRadius (H : ℝ) : ℝ := Real.sqrt (H / (2 * Real.pi))

def centralMain (H : ℝ) : ℝ := Real.sqrt (H / (H - 2)) * (1 + (2 : ℝ) ^ (-190 / H))

def centralHighError (H : ℝ) : ℝ := peelRadius H * (40 * Real.exp (-H / 50))

def peelCorrection (h : ℕ) : ℝ := 1 + 50 * (1 / (2 : ℝ) ^ h)

def outsideBudget (h : ℕ) (σ B s : ℝ) : ℝ :=
  peelRadius (h : ℝ) * (B / s) *
    (40 * σ ^ h + 2880 * (s / B) * (2 : ℝ) ^ (-(h : ℝ) / 5))

theorem exp_neg_le_six {x : ℝ} (xPositive : 0 < x) :
    Real.exp (-x) ≤ 720 / x ^ 6 := by
  have polynomial : x ^ 6 / 720 ≤ Real.exp x := by
    have raw := Real.pow_div_factorial_le_exp x xPositive.le 6
    norm_num [Nat.factorial] at raw
    exact raw
  rw [Real.exp_neg, ← inv_div]
  exact inv_anti₀ (by positivity) polynomial

theorem log_two_bounds : (1 / 2 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 7 / 10 := by
  refine ⟨?_, Real.log_two_lt_d9.le.trans (by norm_num)⟩
  have lower := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith only [lower, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]

theorem peelRadius_le_rank {H : ℝ} (hLarge : 8192 ≤ H) : peelRadius H ≤ H := by
  have hPositive : 0 < H := by linarith
  rw [peelRadius, Real.sqrt_le_left hPositive.le]
  have first : H / (2 * Real.pi) ≤ H := by
    apply (div_le_iff₀ Real.two_pi_pos).mpr
    have product := mul_le_mul_of_nonneg_left
      (show (1 : ℝ) ≤ 2 * Real.pi by linarith only [Real.pi_gt_three]) hPositive.le
    simpa only [mul_one] using product
  have second : H ≤ H ^ 2 := by
    nlinarith only [mul_nonneg hPositive.le (show 0 ≤ H - 1 by linarith)]
  exact first.trans second

theorem centralMain_le {H : ℝ} (hLarge : 8192 ≤ H) :
    centralMain H ≤ 2 - (87 / 2 : ℝ) / H := by
  have hPositive : 0 < H := by linarith
  have prevPositive : 0 < H - 2 := by linarith
  have rootBound : Real.sqrt (H / (H - 2)) ≤ 1 + 2 / H := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    have divide : 2 / (H - 2) ≤ 4 / H :=
      (div_le_div_iff₀ prevPositive hPositive).mpr (by linarith)
    calc
      _ = 1 + 2 / (H - 2) := by
        field_simp [prevPositive.ne']
        ring
      _ ≤ 1 + 4 / H := by linarith only [divide]
      _ ≤ 1 + 4 / H + (2 / H) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      _ = _ := by ring
  let x := 190 * Real.log 2 / H
  have xNonnegative : 0 ≤ x := div_nonneg (by linarith only [log_two_bounds.1]) hPositive.le
  have xOne : x ≤ 1 := by
    exact (div_le_iff₀ hPositive).mpr (by linarith only [log_two_bounds.2, hLarge])
  have xLower : 95 / H ≤ x :=
    div_le_div_of_nonneg_right (by linarith only [log_two_bounds.1]) hPositive.le
  have expBound : Real.exp (-x) ≤ 1 - x / 2 := by
    calc
      _ ≤ 1 / (1 + x) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by linarith) (by simpa only [add_comm] using Real.add_one_le_exp x)
      _ ≤ _ := (div_le_iff₀ (by linarith : 0 < 1 + x)).mpr
        (by nlinarith only [mul_nonneg xNonnegative (sub_nonneg.mpr xOne)])
  have dampingEq : (2 : ℝ) ^ (-190 / H) = Real.exp (-x) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    unfold x
    congr 1
    ring
  have dampingLe : (2 : ℝ) ^ (-190 / H) ≤ 1 - (95 / 2 : ℝ) / H := by
    rw [dampingEq]
    apply expBound.trans
    rw [show (95 / 2 : ℝ) / H = (95 / H) / 2 by ring]
    exact sub_le_sub_left (div_le_div_of_nonneg_right xLower (by norm_num)) 1
  unfold centralMain
  calc
    _ ≤ (1 + 2 / H) * (2 - (95 / 2 : ℝ) / H) := by
      refine mul_le_mul rootBound ?_ (by positivity) (by positivity)
      linarith only [dampingLe]
    _ = 2 - (87 / 2 : ℝ) / H - 95 / H ^ 2 := by ring
    _ ≤ _ := sub_le_self _ (by positivity)

theorem centralHighError_le {H : ℝ} (hLarge : 8192 ≤ H) :
    centralHighError H ≤ 1 / H := by
  have hPositive : 0 < H := by linarith
  have big : (40 * 720 * (50 : ℝ) ^ 6) ≤ H ^ 4 :=
    (by norm_num : (40 * 720 * (50 : ℝ) ^ 6) ≤ (8192 : ℝ) ^ 4).trans
      (pow_le_pow_left₀ (by norm_num) hLarge _)
  unfold centralHighError
  rw [neg_div]
  calc
    _ ≤ H * (40 * (720 / (H / 50) ^ 6)) :=
      mul_le_mul (peelRadius_le_rank hLarge)
        (mul_le_mul_of_nonneg_left (exp_neg_le_six (by positivity)) (by norm_num))
        (by positivity) hPositive.le
    _ = (40 * 720 * (50 : ℝ) ^ 6) / H ^ 5 := by
      field_simp [hPositive.ne']
    _ ≤ H ^ 4 / H ^ 5 := div_le_div_of_nonneg_right big (by positivity)
    _ = _ := by
      rw [show H ^ 5 = H ^ 4 * H by rfl, div_mul_eq_div_div, div_self (pow_ne_zero _ hPositive.ne')]

theorem peelCorrection_le {h : ℕ} (hLarge : 8192 ≤ h) :
    peelCorrection h ≤ 1 + 1 / (h : ℝ) := by
  let H : ℝ := h
  have hLarge' : (8192 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hLarge
  have hPositive : 0 < H := by dsimp only [H]; linarith
  have powerExp : 1 / (2 : ℝ) ^ h = Real.exp (-(Real.log 2 * H)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.exp_neg, one_div]
  have upper := Real.exp_le_exp.mpr
    (show -(Real.log 2 * H) ≤ -(H / 2) from by
      have p := mul_le_mul_of_nonneg_right log_two_bounds.1 hPositive.le
      linarith only [p])
  have big : (50 * 720 * (2 : ℝ) ^ 6) ≤ H ^ 5 :=
    (by norm_num : (50 * 720 * (2 : ℝ) ^ 6) ≤ (8192 : ℝ) ^ 5).trans
      (pow_le_pow_left₀ (by norm_num) hLarge' _)
  have bound : 50 * (1 / (2 : ℝ) ^ h) ≤ 1 / H := calc
    _ ≤ 50 * (720 / (H / 2) ^ 6) := by
      rw [powerExp]
      exact mul_le_mul_of_nonneg_left (upper.trans (exp_neg_le_six (by positivity))) (by norm_num)
    _ = (50 * 720 * (2 : ℝ) ^ 6) / H ^ 6 := by
      field_simp [hPositive.ne']
    _ ≤ H ^ 5 / H ^ 6 := div_le_div_of_nonneg_right big (by positivity)
    _ = _ := by
      rw [show H ^ 6 = H ^ 5 * H by rfl, div_mul_eq_div_div, div_self (pow_ne_zero _ hPositive.ne')]
  exact add_le_add le_rfl bound

theorem outsideBudget_corrected_le {h : ℕ} {σ B s : ℝ}
    (hLarge : 8192 ≤ h) (σPositive : 0 < σ) (σRank : σ ≤ 1 / (h : ℝ))
    (BPositive : 0 < B) (sPositive : 0 < s) (ratioBound : B / s ≤ 2 / σ ^ 10) :
    peelCorrection h * outsideBudget h σ B s ≤ 1 / (h : ℝ) := by
  let H : ℝ := h
  have hLarge' : (8192 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hLarge
  have hLargeR : (8192 : ℝ) ≤ H := hLarge'
  have hPositive : 0 < H := by linarith
  have invRankLe : 1 / H ≤ 1 := (div_le_iff₀ hPositive).mpr (by linarith)
  have σOne : σ ≤ 1 := σRank.trans invRankLe
  have correctionLe : peelCorrection h ≤ 2 :=
    (peelCorrection_le hLarge).trans (by linarith only [invRankLe])
  have widthProduct : (B / s) * (s / B) = 1 := by
    field_simp [BPositive.ne', sPositive.ne']
  have exponentSplit : σ ^ h = σ ^ 10 * σ ^ (h - 10) := by
    rw [← pow_add, show 10 + (h - 10) = h by omega]
  have smallPower : σ ^ (h - 10) ≤ 1 / H ^ 4 := calc
    _ = σ ^ 4 * σ ^ (h - 14) := by rw [← pow_add, show 4 + (h - 14) = h - 10 by omega]
    _ ≤ σ ^ 4 := mul_le_of_le_one_right (pow_nonneg σPositive.le _) (pow_le_one₀ σPositive.le σOne)
    _ ≤ (1 / H) ^ 4 := pow_le_pow_left₀ σPositive.le σRank _
    _ = _ := by rw [div_pow, one_pow]
  have firstTerm : (B / s) * (40 * σ ^ h) ≤ 80 / H ^ 4 := calc
    _ ≤ (2 / σ ^ 10) * (40 * σ ^ h) := mul_le_mul_of_nonneg_right ratioBound (by positivity)
    _ = 80 * σ ^ (h - 10) := by
      rw [exponentSplit]
      field_simp [σPositive.ne']
      ring
    _ ≤ _ := by
      rw [← mul_one_div]
      exact mul_le_mul_of_nonneg_left smallPower (by norm_num)
  have secondTerm :
      (B / s) * (2880 * (s / B) * (2 : ℝ) ^ (-H / 5)) ≤ 2880 * Real.exp (-(H / 10)) := by
    calc
      _ = 2880 * ((B / s) * (s / B)) * (2 : ℝ) ^ (-H / 5) := by ring
      _ ≤ _ := by
        rw [widthProduct, mul_one, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have x := mul_le_mul_of_nonneg_right log_two_bounds.1 hPositive.le
        linarith only [x]
  have outsideComparison :
      (B / s) * (40 * σ ^ h + 2880 * (s / B) * (2 : ℝ) ^ (-H / 5)) ≤
        80 / H ^ 4 + 2880 * Real.exp (-(H / 10)) := by
    rw [mul_add]
    exact add_le_add firstTerm secondTerm
  have tinyFirst : (2 * H) * (80 / H ^ 4) ≤ 1 / (2 * H) := calc
    _ = 160 / H ^ 3 := by
      field_simp [hPositive.ne']
      ring
    _ ≤ (H ^ 2 / 2) / H ^ 3 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8192) hLargeR 2
      linarith only [hp]
    _ = _ := by
      field_simp [hPositive.ne']
  have tinySecond : (2 * H) * (2880 * Real.exp (-(H / 10))) ≤ 1 / (2 * H) := calc
    _ ≤ (2 * H) * (2880 * (720 / (H / 10) ^ 6)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (exp_neg_le_six (by positivity)) (by norm_num)) (by positivity)
    _ = (2 * 2880 * 720 * (10 : ℝ) ^ 6) / H ^ 5 := by
      field_simp [hPositive.ne']
    _ ≤ (H ^ 4 / 2) / H ^ 5 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8192) hLargeR 4
      linarith only [hp]
    _ = _ := by
      field_simp [hPositive.ne']
  unfold outsideBudget
  change peelCorrection h * (peelRadius H * (B / s) *
    (40 * σ ^ h + 2880 * (s / B) * (2 : ℝ) ^ (-H / 5))) ≤ 1 / H
  calc
    _ = (peelCorrection h * peelRadius H) *
        ((B / s) * (40 * σ ^ h + 2880 * (s / B) * (2 : ℝ) ^ (-H / 5))) := by ring
    _ ≤ (2 * H) * (80 / H ^ 4 + 2880 * Real.exp (-(H / 10))) := by
      apply mul_le_mul _ outsideComparison (by positivity) (by positivity)
      exact mul_le_mul correctionLe (peelRadius_le_rank hLargeR)
        (Real.sqrt_nonneg _) (by norm_num)
    _ ≤ 1 / (2 * H) + 1 / (2 * H) := by rw [mul_add]; exact add_le_add tinyFirst tinySecond
    _ = _ := by ring

/-- Strict finite contraction margin when the literal proved upper bounds
are added. Used for the actual winding expectation, not for the shell. -/
theorem expectation_budget_lt {h : ℕ} {σ B s : ℝ}
    (hLarge : 8192 ≤ h) (σPositive : 0 < σ) (σRank : σ ≤ 1 / (h : ℝ))
    (BPositive : 0 < B) (sPositive : 0 < s) (ratioBound : B / s ≤ 2 / σ ^ 10) :
    peelCorrection h * (centralMain (h : ℝ) + centralHighError (h : ℝ)) +
        peelCorrection h * outsideBudget h σ B s < 2 - 1 / (h : ℝ) := by
  let H : ℝ := h
  have hLargeR : (8192 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hLarge
  have hPositive : 0 < H := by dsimp only [H]; linarith
  have sumPositive : 0 ≤ centralMain H + centralHighError H := by
    unfold centralMain centralHighError peelRadius
    positivity
  have centralLe :
      centralMain H + centralHighError H ≤ 2 - (85 / 2 : ℝ) / H := by
    calc
      _ ≤ (2 - (87 / 2 : ℝ) / H) + 1 / H :=
        add_le_add (centralMain_le hLargeR) (centralHighError_le hLargeR)
      _ = _ := by ring
  change peelCorrection h * (centralMain H + centralHighError H) +
    peelCorrection h * outsideBudget h σ B s < 2 - 1 / H
  calc
    _ ≤ (1 + 1 / H) * (2 - (85 / 2 : ℝ) / H) + 1 / H :=
      add_le_add
        (mul_le_mul (peelCorrection_le hLarge) centralLe sumPositive (by positivity))
        (outsideBudget_corrected_le hLarge σPositive σRank BPositive sPositive ratioBound)
    _ = 2 - (79 / 2 : ℝ) / H - (85 / 2 : ℝ) / H ^ 2 := by ring
    _ ≤ 2 - (79 / 2 : ℝ) / H := sub_le_self _ (by positivity)
    _ < _ := sub_lt_sub_left (div_lt_div_of_pos_right (by norm_num) hPositive) _

end KiwiLean.R189.WindingContractionArithmetic
