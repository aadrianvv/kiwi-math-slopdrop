import KiwiLean.R189.CentralPowerKernel
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# R189 small peels: the sharp central low-energy estimate

This is SMALL-PEELS.md §1.4, lines 217–239. We obtain the stated Beta
moment majorant without a series expansion. Put c = A l and q = 1−2c/H.
The inequality log x ≤ x−1 turns the tilted integrand into a dilated
power kernel of the *same* exponent. The exact dilation factor is
1/√q; no extra order-1/H normalization error is paid.

The actual Gaussian low-energy sum can therefore use the source's
factor 2^(-2.95/H) at nonzero vectors. Off-central errors and the
choice of a winding vector are not asserted here.
-/

noncomputable section

open MeasureTheory Set
open KiwiLean.R189.CentralPowerKernel

namespace KiwiLean.R189.SharpCentralScore

/-- The literal source integrand for one energy level, with c=A·l. -/
def tiltedKernel (H c u : ℝ) : ℝ :=
  (1 + u ^ 2) ^ (-H / 2) * Real.exp (-c / (1 + u ^ 2))

theorem tiltedKernel_continuous (H c : ℝ) : Continuous (tiltedKernel H c) := by
  have yContinuous : Continuous fun u : ℝ => 1 + u ^ 2 := by fun_prop
  have yPositive (u : ℝ) : 0 < 1 + u ^ 2 := by positivity
  exact (yContinuous.rpow_const (fun u => Or.inl (yPositive u).ne')).mul
    (Real.continuous_exp.comp (continuous_const.div yContinuous fun u => (yPositive u).ne'))

/-- The crucial pointwise identity: the logarithmic majorant cancels
the old denominator, replacing u² with (1−2c/H)u². -/
theorem tiltedKernel_le_dilated {H c : ℝ} (hPositive : 0 < H)
    (qPositive : 0 < 1 - 2 * c / H) (u : ℝ) :
    tiltedKernel H c u ≤
      Real.exp (-c) * powerKernel (H / 2) (Real.sqrt (1 - 2 * c / H) * u) := by
  let q := 1 - 2 * c / H
  let y := 1 + u ^ 2
  let z := 1 + q * u ^ 2
  have yPos : 0 < y := by dsimp only [y]; positivity
  have zPos : 0 < z := by dsimp only [z]; positivity
  have fracPos := div_pos zPos yPos
  have fracId : z / y - 1 = -(2 * c / H) * (u ^ 2 / y) := by
    dsimp only [z, q]
    rw [sub_eq_iff_eq_add]
    field_simp [yPos.ne', hPositive.ne']
    dsimp only [y]
    ring
  have logBudget := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos fracPos)
    (div_nonneg hPositive.le (by norm_num : (0 : ℝ) ≤ 2))
  have tiltLe : c * (u ^ 2 / y) ≤ -(H / 2) * Real.log (z / y) := by
    rw [fracId] at logBudget
    have cancel : H / 2 * (-(2 * c / H) * (u ^ 2 / y)) = -(c * (u ^ 2 / y)) := by
      field_simp [hPositive.ne', yPos.ne']
    rw [cancel] at logBudget
    linarith only [logBudget]
  have dilation : 1 + (Real.sqrt q * u) ^ 2 = z := by
    rw [mul_pow, Real.sq_sqrt qPositive.le]
  have logZ : Real.log z = Real.log y + Real.log (z / y) := by
    rw [Real.log_div zPos.ne' yPos.ne']
    ring
  change y ^ (-H / 2) * Real.exp (-c / y) ≤
    Real.exp (-c) * (1 + (Real.sqrt q * u) ^ 2) ^ (-(H / 2))
  rw [dilation, Real.rpow_def_of_pos yPos, Real.rpow_def_of_pos zPos,
    ← Real.exp_add, ← Real.exp_add, logZ]
  apply Real.exp_le_exp.mpr
  calc
    _ = -c + Real.log y * (-(H / 2)) + c * (u ^ 2 / y) := by
      field_simp [yPos.ne']
      dsimp only [y]
      ring
    _ ≤ _ := by nlinarith only [tiltLe]

/-- Exact dilation factor for the majorizing kernel on the whole line.
The interval on the left is the interval actually used in §1.4. -/
theorem tiltedKernel_integral_le {H c : ℝ} (hOne : 1 < H)
    (qPositive : 0 < 1 - 2 * c / H) :
    (∫ u : ℝ in (-1 : ℝ)..1, tiltedKernel H c u) ≤
      (Real.exp (-c) * (Real.sqrt (1 - 2 * c / H))⁻¹) *
        (∫ u : ℝ, powerKernel (H / 2) u) := by
  let a := Real.sqrt (1 - 2 * c / H)
  let major : ℝ → ℝ := fun u => Real.exp (-c) * powerKernel (H / 2) (a * u)
  have aPos : 0 < a := Real.sqrt_pos.mpr qPositive
  have baseIntegrable := (powerKernel_integral (show (1 / 2 : ℝ) < H / 2 by linarith)).1
  have majorIntegrable : Integrable major := (baseIntegrable.comp_mul_left' aPos.ne').const_mul _
  calc
    _ ≤ ∫ u : ℝ, major u := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      calc
        _ ≤ ∫ u in Ioc (-1 : ℝ) 1, major u :=
          integral_mono_ae (((tiltedKernel_continuous H c).intervalIntegrable _ _).1)
            majorIntegrable.integrableOn
            (ae_of_all _ (tiltedKernel_le_dilated (by linarith) qPositive))
        _ ≤ _ := setIntegral_le_integral majorIntegrable
          (ae_of_all _ fun u => by unfold major powerKernel; positivity)
    _ = _ := by
      change (∫ u : ℝ, Real.exp (-c) * powerKernel (H / 2) (a * u)) = _
      rw [integral_const_mul, Measure.integral_comp_mul_left,
        abs_of_nonneg (inv_nonneg.mpr aPos.le), smul_eq_mul, mul_assoc]

/-- Literal range for the changed heat scale A=e^(4/H). -/
theorem sharpScale_control {H : ℝ} (hLarge : 8192 ≤ H) :
    1 + 4 / H ≤ Real.exp (4 / H) ∧ Real.exp (4 / H) ≤ 1001 / 1000 := by
  have hPositive : 0 < H := by linarith
  refine ⟨by simpa only [add_comm] using Real.add_one_le_exp (4 / H), ?_⟩
  have logLower := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1001 / 1000 by norm_num)
  norm_num at logLower
  have argLe : 4 / H ≤ Real.log (1001 / 1000 : ℝ) := by
    exact ((div_le_iff₀ hPositive).mpr (show 4 ≤ (1 / 1001 : ℝ) * H by linarith)).trans logLower
  exact (Real.exp_le_exp.mpr argLe).trans_eq (Real.exp_log (by norm_num))

/-- The score written in SMALL-PEELS.md:236. -/
def rankScore (x : ℝ) : ℝ := -4 * x - Real.log (1 - (1001 / 500 : ℝ) * x) / 2

private theorem rankScore_near_zero {x : ℝ} (xNonneg : 0 ≤ x) (xSmall : x ≤ 1 / 50) :
    rankScore x ≤ -(59 / 20 : ℝ) * x := by
  let d := 1 - (1001 / 500 : ℝ) * x
  have dLower : (23999 / 25000 : ℝ) ≤ d := by dsimp only [d]; linarith only [xSmall]
  have dPos : 0 < d := by linarith only [dLower]
  have logLower := Real.one_sub_inv_le_log_of_pos dPos
  have logCost : -(Real.log d) / 2 ≤ ((1001 / 1000 : ℝ) * x) / d := by
    have invCost : -(1 - d⁻¹) / 2 = ((1001 / 1000 : ℝ) * x) / d := by
      field_simp [dPos.ne']
      dsimp only [d]
      ring
    linarith only [logLower, invCost]
  have coeff : (1001 / 1000 : ℝ) ≤ (21 / 20) * d := by linarith only [dLower]
  have cost : ((1001 / 1000 : ℝ) * x) / d ≤ (21 / 20) * x :=
    (div_le_iff₀ dPos).mpr (by nlinarith only [mul_le_mul_of_nonneg_right coeff xNonneg])
  change -4 * x - Real.log d / 2 ≤ _
  linarith only [logCost.trans cost]

private theorem rankScore_far_endpoint : rankScore (2 / 5) < -(79 / 100 : ℝ) := by
  let d : ℝ := 1 - (1001 / 500) * (2 / 5)
  have dPos : 0 < d := by norm_num [d]
  have expLower : d⁻¹ < Real.exp (81 / 50) := by
    have taylor := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 81 / 50 by norm_num) 7
    refine lt_of_lt_of_le ?_ taylor
    norm_num [d, Finset.sum_range_succ, Nat.factorial_succ]
  have logLower := Real.log_lt_log (inv_pos.mpr dPos) expLower
  rw [Real.log_inv, Real.log_exp] at logLower
  change -4 * (2 / 5 : ℝ) - Real.log d / 2 < _
  linarith only [logLower]

private theorem rankScore_away_zero {x : ℝ} (xLeft : (1 / 50 : ℝ) ≤ x)
    (xRight : x ≤ 2 / 5) : rankScore x ≤ -(59 / 1000 : ℝ) := by
  let lo : ℝ := 1 / 50
  let hi : ℝ := 2 / 5
  let a := (hi - x) / (hi - lo)
  let b := (x - lo) / (hi - lo)
  let d := fun t : ℝ => 1 - (1001 / 500 : ℝ) * t
  have width : 0 < hi - lo := by norm_num [hi, lo]
  have aNonneg : 0 ≤ a := div_nonneg (sub_nonneg.mpr xRight) width.le
  have bNonneg : 0 ≤ b := div_nonneg (sub_nonneg.mpr xLeft) width.le
  have sum : a + b = 1 := by dsimp only [a, b]; field_simp [width.ne']; ring
  have split : a * lo + b * hi = x := by dsimp only [a, b]; field_simp [width.ne']; ring
  have dsplit : a * d lo + b * d hi = d x := by
    dsimp only [d]
    calc
      _ = (a + b) - (1001 / 500 : ℝ) * (a * lo + b * hi) := by ring
      _ = _ := by rw [sum, split]
  have logConcave := strictConcaveOn_log_Ioi.concaveOn.2
    (show d lo ∈ Ioi (0 : ℝ) by norm_num [d, lo])
    (show d hi ∈ Ioi (0 : ℝ) by norm_num [d, hi]) aNonneg bNonneg sum
  simp only [smul_eq_mul, dsplit] at logConcave
  have scoreLe : rankScore x ≤ a * rankScore lo + b * rankScore hi := by
    change -4 * x - Real.log (d x) / 2 ≤
      a * (-4 * lo - Real.log (d lo) / 2) + b * (-4 * hi - Real.log (d hi) / 2)
    calc
      _ = -4 * (a * lo + b * hi) - Real.log (d x) / 2 := by rw [split]
      _ ≤ -4 * (a * lo + b * hi) - (a * Real.log (d lo) + b * Real.log (d hi)) / 2 := by
        exact sub_le_sub_left (div_le_div_of_nonneg_right logConcave (by norm_num)) _
      _ = _ := by ring
  have loLe : rankScore lo ≤ -(59 / 1000 : ℝ) := by
    have := rankScore_near_zero (show 0 ≤ lo by norm_num [lo]) (show lo ≤ 1 / 50 by rfl)
    norm_num [lo] at this
    exact this
  have hiLe : rankScore hi ≤ -(59 / 1000 : ℝ) :=
    rankScore_far_endpoint.le.trans (by norm_num)
  calc
    _ ≤ a * (-(59 / 1000 : ℝ)) + b * (-(59 / 1000 : ℝ)) :=
      scoreLe.trans (add_le_add (mul_le_mul_of_nonneg_left loLe aNonneg)
        (mul_le_mul_of_nonneg_left hiLe bNonneg))
    _ = _ := by linarith only [sum]

/-- The two source subintervals give a uniform loss for every nonzero energy. -/
theorem rankScore_le_nonzero_energy {H l : ℝ} (hLarge : 8192 ≤ H)
    (energyFloor : Real.log 2 ≤ l) (energyCeiling : l ≤ (2 / 5 : ℝ) * H) :
    rankScore (l / H) ≤ -(59 / 20 : ℝ) * Real.log 2 / H := by
  have hPos : 0 < H := by linarith
  let x := l / H
  have logOne : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have logNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have xNonneg : 0 ≤ x := div_nonneg (logNonneg.trans energyFloor) hPos.le
  have xCeiling : x ≤ 2 / 5 := (div_le_iff₀ hPos).mpr energyCeiling
  have xFloor : Real.log 2 / H ≤ x := div_le_div_of_nonneg_right energyFloor hPos.le
  by_cases xSmall : x ≤ 1 / 50
  · calc
      _ ≤ -(59 / 20 : ℝ) * x := rankScore_near_zero xNonneg xSmall
      _ ≤ -(59 / 20 : ℝ) * (Real.log 2 / H) :=
        mul_le_mul_of_nonpos_left xFloor (by norm_num)
      _ = _ := by ring
  · have logRatio : Real.log 2 / H ≤ 1 / 50 :=
      (div_le_iff₀ hPos).mpr (by linarith only [logOne, hLarge])
    calc
      _ ≤ -(59 / 1000 : ℝ) := rankScore_away_zero (le_of_not_ge xSmall) xCeiling
      _ = -(59 / 20 : ℝ) * (1 / 50) := by norm_num
      _ ≤ -(59 / 20 : ℝ) * (Real.log 2 / H) :=
        mul_le_mul_of_nonpos_left logRatio (by norm_num)
      _ = _ := by ring

/-- One sharp central term, with its actual leading square-root factor. -/
theorem sharp_low_energy_term {H l : ℝ} (hLarge : 8192 ≤ H)
    (energyNonneg : 0 ≤ l) (energyCeiling : l ≤ (2 / 5 : ℝ) * H) :
    Real.sqrt (H / (2 * Real.pi)) *
        (∫ u : ℝ in (-1 : ℝ)..1, tiltedKernel H (Real.exp (4 / H) * l) u) ≤
      Real.sqrt (H / (H - 2)) * (Real.exp (-l) * Real.exp (rankScore (l / H))) := by
  let A := Real.exp (4 / H)
  let x := l / H
  let q := 1 - 2 * (A * l) / H
  let d := 1 - (1001 / 500 : ℝ) * x
  have hPos : 0 < H := by linarith
  have xNonneg : 0 ≤ x := div_nonneg energyNonneg hPos.le
  have xCeiling : x ≤ 2 / 5 := (div_le_iff₀ hPos).mpr energyCeiling
  have dPos : 0 < d := by dsimp only [d]; linarith only [xCeiling]
  have scale := sharpScale_control hLarge
  have qLower : d ≤ q := by
    have scaleX : A * x ≤ (1001 / 1000 : ℝ) * x :=
      mul_le_mul_of_nonneg_right scale.2 xNonneg
    have qForm : q = 1 - 2 * A * x := by dsimp only [q, x]; ring
    rw [qForm]
    dsimp only [d]
    linarith only [scaleX]
  have qPos := dPos.trans_le qLower
  have scaleEnergy : (1 + 4 / H) * l ≤ A * l :=
    mul_le_mul_of_nonneg_right scale.1 energyNonneg
  have logLe : Real.log d ≤ Real.log q := Real.log_le_log dPos qLower
  have scoreLe : -(A - 1) * l - Real.log q / 2 ≤ rankScore x := by
    change -(A - 1) * l - Real.log q / 2 ≤ -4 * x - Real.log d / 2
    have scaled : l + 4 * x ≤ A * l := by
      calc
        _ = (1 + 4 / H) * l := by dsimp only [x]; ring
        _ ≤ _ := scaleEnergy
    linarith only [scaled, logLe]
  have factor : Real.exp (-(A * l)) * (Real.sqrt q)⁻¹ ≤
      Real.exp (-l) * Real.exp (rankScore x) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg qPos.le, Real.rpow_def_of_pos qPos,
      ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc
      _ = -l + (-(A - 1) * l - Real.log q / 2) := by ring
      _ ≤ _ := add_le_add le_rfl scoreLe
  let radius := Real.sqrt (H / (2 * Real.pi))
  let k : ℝ := ∫ u : ℝ, powerKernel (H / 2) u
  have normal : radius * k ≤ Real.sqrt (H / (H - 2)) := by
    simpa only [radius, k, powerKernel, neg_div] using
      central_normalization_le (show 2 < H by linarith)
  have actual := tiltedKernel_integral_le (show 1 < H by linarith) (c := A * l) qPos
  calc
    _ ≤ radius * ((Real.exp (-(A * l)) * (Real.sqrt q)⁻¹) * k) :=
      mul_le_mul_of_nonneg_left actual (Real.sqrt_nonneg _)
    _ = (radius * k) * (Real.exp (-(A * l)) * (Real.sqrt q)⁻¹) := by ring
    _ ≤ _ := mul_le_mul normal factor (by positivity) (Real.sqrt_nonneg _)

end KiwiLean.R189.SharpCentralScore
