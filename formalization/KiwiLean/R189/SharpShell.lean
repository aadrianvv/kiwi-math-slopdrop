import KiwiLean.R189.SharpShellDyadic
import KiwiLean.R189.WindingShell

/-!
# R189 small peels: actual sharp shell failure is below 0.003/H

The last, tiny-radius event in SMALL-PEELS.md §1.1 pays the literal
factor σ^(βH−2−β). At large rank this exponent is nonnegative, so
there is no hidden lower bound on σ. Together with the actual upper
and dyadic tails this gives a failure cost strictly below 1/(200H).
-/

noncomputable section

open MeasureTheory Module Set
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.GaussianMoment KiwiLean.R189.WindingExpectation
open KiwiLean.R189.SmallScaleGaussian KiwiLean.R189.WindingContractionArithmetic
open KiwiLean.R189.WindingShellCore KiwiLean.R189.WindingShellBands
open KiwiLean.R189.WindingShell KiwiLean.R189.SharpShellCore KiwiLean.R189.SharpShellDyadic

namespace KiwiLean.R189.SharpShell

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual tiny event pays the explicit σ exponent from (76)–(78). -/
theorem sharp_tiny_event_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] [Nontrivial L] {β σ B : ℝ}
    (P : ShellScales (Module.finrank ℝ E) σ B)
    (BUpper : B ≤ 200 * σ ^ (-1 - β)) (widthPower : 4 * σ ^ (-β) ≤ B * σ)
    (massL : theta L σ 0 ≤ 2) (massDual : theta (integralDual L) σ 0 ≤ 2) :
    let H := (Module.finrank ℝ E : ℝ)
    eventMass L B (tinyBand L B σ) ≤
      800 * H * (Real.exp (H / 2) * (4 : ℝ) ^ (-H)) * σ ^ (β * H - 2 - β) := by
  intro H
  let h := Module.finrank ℝ E
  let g := shellRadius h B
  let X := B * σ
  let C := 1 / σ
  let c₀ := Real.sqrt (Real.log 2 / Real.pi)
  let lo := σ * c₀
  have hPositive : 0 < H := P.rank_real_positive
  have gPositive : 0 < g := P.radius_positive
  have xPositive : 0 < X := mul_pos P.bPositive P.sigmaPositive
  have cPositive : 0 < C := one_div_pos.mpr P.sigmaPositive
  have logTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have c₀Pos : 0 < c₀ := Real.sqrt_pos.mpr (div_pos logTwoPos Real.pi_pos)
  have loPositive : 0 < lo := mul_pos P.sigmaPositive c₀Pos
  have widthEq : B / X = C := by
    unfold X C
    field_simp [P.bPositive.ne', P.sigmaPositive.ne']
  have dualWidth : X / B = σ := by unfold X; field_simp [P.bPositive.ne']
  have norms (v : NonzeroPoint L) (hv : v ∈ tinyBand L B σ) :
      lo ≤ ‖(v.1 : E)‖ ∧ ‖(v.1 : E)‖ ≤ C * peelRadius H := by
    change ‖(v.1 : E)‖ ≤ g / X at hv
    refine ⟨nonzero_norm_lower_at_small_mass L P.sigmaPositive massL v.1 v.2, hv.trans_eq ?_⟩
    dsimp only [g, shellRadius, X, C, H, h]
    field_simp [P.bPositive.ne', P.sigmaPositive.ne']
  have ratio : theta L C 0 / theta L B 0 ≤ 2 / X ^ h := by
    rw [← widthEq]
    exact shell_theta_ratio_le L P.bPositive xPositive massDual dualWidth.le
  have rootRatio : peelRadius H / c₀ = Real.sqrt (H / (2 * Real.log 2)) := by
    unfold peelRadius c₀
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp [Real.pi_ne_zero, logTwoPos.ne']
  have rootBound : Real.sqrt (H / (2 * Real.log 2)) ≤ H := by
    apply (Real.sqrt_le_left hPositive.le).mpr
    have denomAtLeastOne : 1 ≤ 2 * Real.log 2 := by linarith only [log_two_bounds.1]
    exact (div_le_self hPositive.le denomAtLeastOne).trans
      (by nlinarith only [mul_nonneg hPositive.le (show 0 ≤ H - 1 by linarith only [P.rank_real_large])])
  have widthRatio : B / σ ≤ 200 * σ ^ (-2 - β) := by
    calc
      _ ≤ (200 * σ ^ (-1 - β)) / σ := div_le_div_of_nonneg_right BUpper P.sigmaPositive.le
      _ = _ := by
        rw [show -2 - β = (-1 - β) - 1 by ring,
          Real.rpow_sub P.sigmaPositive (-1 - β) 1, Real.rpow_one]
        ring
  have radiusRatio : g / lo ≤ 200 * H * σ ^ (-2 - β) := by
    calc
      _ = (B / σ) * (peelRadius H / c₀) := by unfold g shellRadius lo; ring
      _ ≤ (B / σ) * H := by
        rw [rootRatio]
        exact mul_le_mul_of_nonneg_left rootBound (div_nonneg P.bPositive.le P.sigmaPositive.le)
      _ ≤ (200 * σ ^ (-2 - β)) * H := mul_le_mul_of_nonneg_right widthRatio hPositive.le
      _ = _ := by ring
  have decay : 1 / X ^ h ≤ (4 : ℝ) ^ (-H) * σ ^ (β * H) := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg xPositive.le]
    calc
      _ ≤ (4 * σ ^ (-β)) ^ (-H) :=
        Real.rpow_le_rpow_of_nonpos
          (mul_pos (by norm_num) (Real.rpow_pos_of_pos P.sigmaPositive _))
          widthPower (neg_nonpos.mpr hPositive.le)
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (Real.rpow_nonneg P.sigmaPositive.le _),
          ← Real.rpow_mul P.sigmaPositive.le]
        congr 2
        ring
  calc
    _ ≤ (Real.exp (H / 2) / lo) * (2 * g) * (theta L C 0 / theta L B 0) :=
      sharp_eventMass_le_capped_gaussian L P massDual cPositive loPositive _ norms
    _ ≤ (Real.exp (H / 2) / lo) * (2 * g) * (2 / X ^ h) :=
      mul_le_mul_of_nonneg_left ratio (by positivity)
    _ = (4 * (g / lo) * Real.exp (H / 2)) * (1 / X ^ h) := by ring
    _ ≤ (4 * (200 * H * σ ^ (-2 - β)) * Real.exp (H / 2)) * ((4 : ℝ) ^ (-H) * σ ^ (β * H)) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left radiusRatio (by norm_num)) (Real.exp_nonneg _))
        decay (div_nonneg zero_le_one (pow_nonneg xPositive.le _))
        (mul_nonneg (mul_nonneg (by norm_num)
          (mul_nonneg (mul_nonneg (by norm_num) hPositive.le) (Real.rpow_nonneg P.sigmaPositive.le _)))
          (Real.exp_nonneg _))
    _ = _ := by
      calc
        _ = 800 * H * (Real.exp (H / 2) * (4 : ℝ) ^ (-H)) *
              (σ ^ (-2 - β) * σ ^ (β * H)) := by ring
        _ = _ := by
          rw [← Real.rpow_add P.sigmaPositive, show -2 - β + β * H = β * H - 2 - β by ring]

/-- At large rank the σ exponent is nonnegative. This comparison is
uniform over all admissible σ, including arbitrarily small widths. -/
theorem sharp_tiny_shell_decay {β σ H : ℝ} (σPositive : 0 < σ) (σLeOne : σ ≤ 1)
    (hNonneg : 0 ≤ H) (rankBudget : 2 + β ≤ β * H) :
    800 * H * (Real.exp (H / 2) * (4 : ℝ) ^ (-H)) * σ ^ (β * H - 2 - β) ≤
      800 * H * Real.exp (-(H / 2)) := by
  have σPower : σ ^ (β * H - 2 - β) ≤ 1 :=
    Real.rpow_le_one σPositive.le σLeOne (by linarith only [rankBudget])
  have ePower : Real.exp (H / 2) * (4 : ℝ) ^ (-H) ≤ Real.exp (-(H / 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), ← Real.exp_add,
      show (4 : ℝ) = 2 * 2 by norm_num,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
    have lower := mul_le_mul_of_nonneg_right log_two_bounds.1 hNonneg
    exact Real.exp_le_exp.mpr (by linarith only [lower])
  calc
    _ ≤ (800 * H * (Real.exp (H / 2) * (4 : ℝ) ^ (-H))) * 1 :=
      mul_le_mul_of_nonneg_left σPower (by positivity)
    _ = 800 * H * (Real.exp (H / 2) * (4 : ℝ) ^ (-H)) := mul_one _
    _ ≤ _ := mul_le_mul_of_nonneg_left ePower (by positivity)

private theorem shell_exp_budget {H C a : ℝ} (hLarge : 8192 ≤ H) (cNonneg : 0 ≤ C)
    (aPositive : 0 < a) (constantBudget : 1000 * C * 720 * a ^ 6 ≤ (8192 : ℝ) ^ 4) :
    C * H * Real.exp (-(H / a)) ≤ (1 / 1000 : ℝ) / H := by
  have hPositive : 0 < H := by linarith
  have polynomial : C * 720 * a ^ 6 ≤ (1 / 1000 : ℝ) * H ^ 4 := by
    have p := constantBudget.trans (pow_le_pow_left₀ (by norm_num) hLarge 4)
    linarith only [p]
  calc
    _ ≤ C * H * (720 / (H / a) ^ 6) :=
      mul_le_mul_of_nonneg_left (exp_neg_le_six (div_pos hPositive aPositive)) (by positivity)
    _ = (C * 720 * a ^ 6) / H ^ 5 := by field_simp [hPositive.ne', aPositive.ne']
    _ ≤ ((1 / 1000 : ℝ) * H ^ 4) / H ^ 5 :=
      div_le_div_of_nonneg_right polynomial (by positivity)
    _ = _ := by field_simp [hPositive.ne']

variable [MeasurableSpace E] [BorelSpace E]

/-- Actual failure of the inclusive shell, with room for the sharp
expectation deficit 0.01/H. No independence is used. -/
theorem sharp_shell_failure_le (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {β σ B : ℝ} (P : ShellScales (Module.finrank ℝ E) σ B)
    (σLeOne : σ ≤ 1) (rankBudget : 2 + β ≤ β * (Module.finrank ℝ E : ℝ))
    (BUpper : B ≤ 200 * σ ^ (-1 - β)) (widthPower : 4 * σ ^ (-β) ≤ B * σ)
    (massL : theta L σ 0 ≤ 2) (massDual : theta (integralDual L) σ 0 ≤ 2) :
    eventMass L B (goodShell L B)ᶜ ≤ (3 / 1000 : ℝ) / (Module.finrank ℝ E : ℝ) := by
  let h := Module.finrank ℝ E
  let H := (h : ℝ)
  have hPos : 0 < h := (by decide : 0 < 8192).trans_le P.rankLarge
  let : Nontrivial L := nontrivial_of_finrank_pos
    (show 0 < Module.finrank ℤ L by rw [ZLattice.rank ℝ L]; exact hPos)
  have hNonnegative : 0 ≤ H := Nat.cast_nonneg _
  have hOne : 1 ≤ H := by linarith only [P.rank_real_large]
  let upper : Set (NonzeroPoint L) := {v | 2 * shellRadius h B < ‖(v.1 : E)‖}
  have cover : (goodShell L B)ᶜ ⊆ lowerTail L B ∪ upper := by
    intro v hv
    change ¬ (shellRadius h B / 2 ≤ ‖(v.1 : E)‖ ∧ ‖(v.1 : E)‖ ≤ 2 * shellRadius h B) at hv
    by_cases low : shellRadius h B / 2 ≤ ‖(v.1 : E)‖
    · exact Or.inr (lt_of_not_ge (fun hi => hv ⟨low, hi⟩))
    · exact Or.inl (lt_of_not_ge low)
  obtain ⟨J, jLower, jUpper⟩ := exists_dyadic_cut ((by norm_num : (2 : ℝ) ≤ 4).trans P.widthProduct)
  have lower := sharp_lower_cover L P jUpper
  have bands := sharp_lower_bands_sum_le L P massDual jLower
  have tiny := (sharp_tiny_event_le L P BUpper widthPower massL massDual).trans
    (sharp_tiny_shell_decay P.sigmaPositive σLeOne hNonnegative rankBudget)
  have upperMass := sharp_upper_tail_le L P massDual
  have upperLe : eventMass L B upper ≤ (1 / 1000 : ℝ) / H := by
    calc
      _ ≤ Real.exp (-(H / 2)) := upperMass
      _ ≤ 1 * H * Real.exp (-(H / 2)) := by
        rw [one_mul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hOne (Real.exp_nonneg _)
      _ ≤ _ := shell_exp_budget P.rank_real_large (by norm_num) (by norm_num) (by norm_num)
  have bandsLe :
      (∑ j ∈ Finset.Icc 1 J, eventMass L B (lowerBand L B j)) ≤ (1 / 1000 : ℝ) / H := by
    calc
      _ ≤ 32 * Real.exp (-(H / 10)) := bands
      _ ≤ 32 * H * Real.exp (-(H / 10)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hOne]) (Real.exp_nonneg _)
      _ ≤ _ := shell_exp_budget P.rank_real_large (by norm_num) (by norm_num) (by norm_num)
  have tinyLe : eventMass L B (tinyBand L B σ) ≤ (1 / 1000 : ℝ) / H :=
    tiny.trans (shell_exp_budget P.rank_real_large (by norm_num) (by norm_num) (by norm_num))
  calc
    _ ≤ eventMass L B (lowerTail L B) + eventMass L B upper :=
      eventMass_cover_le L P.bPositive cover
    _ ≤ ((1 / 1000 : ℝ) / H + (1 / 1000 : ℝ) / H) + (1 / 1000 : ℝ) / H :=
      add_le_add (lower.trans (add_le_add bandsLe tinyLe)) upperLe
    _ = _ := by ring

end KiwiLean.R189.SharpShell
