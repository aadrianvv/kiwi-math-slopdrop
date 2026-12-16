import KiwiLean.R189.WindingShellBands
import KiwiLean.R189.SmallScaleGaussian

/-!
# The tiny norm band and the complete sampling-shell estimate

Below the last dyadic band, the genuine norm floor supplies the inverse
norm bound. The loss B/σ is paid for by the width ratio (Bσ)^(-h),
not by a lower bound on σ. Source: PROOF.md:142–149.
-/

noncomputable section

open Set Module MeasureTheory
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.WindingExpectation KiwiLean.R189.WindingOutsideScales
open KiwiLean.R189.WindingCentralErrors KiwiLean.R189.SmallScaleGaussian
open KiwiLean.R189.WindingContractionArithmetic KiwiLean.R189.WindingShellCore
open KiwiLean.R189.WindingShellBands

namespace KiwiLean.R189.WindingShell

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The terminal small norm event has probability at most 1/(4h).
Its lower norm bound follows from the genuine primal theta mass. -/
theorem eventMass_tinyBand_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] [Nontrivial L] {σ B s : ℝ}
    (P : PeelScales (Module.finrank ℝ E) σ B s)
    (massL : theta L σ 0 ≤ 2) (massDual : theta (integralDual L) σ 0 ≤ 2) :
    eventMass L B (tinyBand L B σ) ≤ 1 / (4 * (Module.finrank ℝ E : ℝ)) := by
  let h := Module.finrank ℝ E
  let H : ℝ := h
  let g := shellRadius h B
  let X := B * σ
  let C := 1 / σ
  let lo := σ * Real.sqrt (Real.log 2 / Real.pi)
  have hLarge : 8192 ≤ h := P.rankLarge
  have hLargeR : (8192 : ℝ) ≤ H := P.rank_real_large
  have hPositive : 0 < H := P.rank_real_positive
  have XPositive : 0 < X := mul_pos P.B_positive P.sigmaPositive
  have CPositive : 0 < C := one_div_pos.mpr P.sigmaPositive
  have logTwoPositive : 0 < Real.log 2 := (by norm_num : (0 : ℝ) < 1 / 2).trans_le log_two_bounds.1
  have logRatioPositive : 0 < Real.log 2 / Real.pi := div_pos logTwoPositive Real.pi_pos
  have loPositive : 0 < lo := mul_pos P.sigmaPositive (Real.sqrt_pos.mpr logRatioPositive)
  have widthEq : B / X = C := by
    unfold X C
    field_simp [P.B_positive.ne', P.sigmaPositive.ne']
  have dualWidthEq : X / B = σ := by unfold X; field_simp [P.B_positive.ne']
  have norms (v : NonzeroPoint L) (hv : v ∈ tinyBand L B σ) :
      lo ≤ ‖(v.1 : E)‖ ∧ ‖(v.1 : E)‖ ≤ C * peelRadius H := by
    change ‖(v.1 : E)‖ ≤ g / X at hv
    refine ⟨nonzero_norm_lower_at_small_mass L P.sigmaPositive massL v.1 v.2, hv.trans_eq ?_⟩
    unfold g shellRadius X C H
    field_simp [P.B_positive.ne', P.sigmaPositive.ne']
  have ratio : theta L C 0 / theta L B 0 ≤ 2 / X ^ h := by
    rw [← widthEq]
    exact shell_theta_ratio_le L P.B_positive XPositive massDual dualWidthEq.le
  have rootRatio : peelRadius H / Real.sqrt (Real.log 2 / Real.pi) = Real.sqrt (H / (2 * Real.log 2)) := by
    unfold peelRadius
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp [Real.pi_ne_zero, logTwoPositive.ne']
  have rootBound : Real.sqrt (H / (2 * Real.log 2)) ≤ H := by
    apply (Real.sqrt_le_left hPositive.le).mpr
    have denomAtLeastOne : 1 ≤ 2 * Real.log 2 := by linarith only [log_two_bounds.1]
    have first : H / (2 * Real.log 2) ≤ H := div_le_self hPositive.le denomAtLeastOne
    have second : H ≤ H ^ 2 := by
      nlinarith only [mul_nonneg hPositive.le (show 0 ≤ H - 1 by linarith)]
    exact first.trans second
  have radiusOverFloor : g / lo ≤ H / σ ^ 10 := calc
    _ = (B / σ) * (peelRadius H / Real.sqrt (Real.log 2 / Real.pi)) := by
      unfold g shellRadius lo
      ring
    _ ≤ (B / σ) * H := by
      rw [rootRatio]
      exact mul_le_mul_of_nonneg_left rootBound (div_nonneg P.B_positive.le P.sigmaPositive.le)
    _ ≤ (1 / σ ^ 10) * H := by
      have width := div_le_div_of_nonneg_right P.BUpper P.sigmaPositive.le
      have same : (1 / σ ^ 9) / σ = 1 / σ ^ 10 := by
        field_simp [P.sigmaPositive.ne']
      rw [same] at width
      exact mul_le_mul_of_nonneg_right width hPositive.le
    _ = _ := by ring
  have XLower : 1 / σ ^ 4 ≤ X := calc
    _ = (1 / σ ^ 5) * σ := by field_simp [P.sigmaPositive.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right P.BLower P.sigmaPositive.le
  have decay : 1 / X ^ h ≤ σ ^ (4 * h) := calc
    _ ≤ 1 / (1 / σ ^ 4) ^ h :=
      div_le_div_of_nonneg_left zero_le_one (pow_pos (one_div_pos.mpr (pow_pos P.sigmaPositive 4)) h)
        (pow_le_pow_left₀ (by positivity) XLower h)
    _ = _ := by rw [div_pow, one_pow, one_div_div, div_one, ← pow_mul]
  have hSubtract : 4 * h - 10 + 10 = 4 * h := by omega
  have σPower : σ ^ (4 * h) = σ ^ (4 * h - 10) * σ ^ 10 := by rw [← pow_add, hSubtract]
  have σHalf : σ ≤ 1 / 2 := P.sigma_half
  have halfPow : (1 / 2 : ℝ) ^ (4 * h - 10) = 1024 * Real.exp (-(4 * H * Real.log 2)) := calc
    _ = 1024 * (1 / 2 : ℝ) ^ (4 * h) := by
      conv_rhs => rw [← hSubtract, pow_add]
      norm_num
      ring
    _ = _ := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
      congr 2
      unfold H
      push_cast
      ring
  have decaysFast :
      σ ^ (4 * h - 10) ≤ 1024 * Real.exp (-(2 * H)) := calc
    _ ≤ (1 / 2 : ℝ) ^ (4 * h - 10) := pow_le_pow_left₀ P.sigmaPositive.le σHalf _
    _ = _ := halfPow
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have b := mul_le_mul_of_nonneg_left log_two_bounds.1 hPositive.le
      linarith only [b]
  have rankExp : H ≤ Real.exp H := by linarith only [Real.add_one_le_exp H]
  change eventMass L B (tinyBand L B σ) ≤ 1 / (4 * H)
  calc
    _ ≤ (Real.exp (H / 2) / lo) * (2 * g) * (theta L C 0 / theta L B 0) :=
      eventMass_le_capped_gaussian L P massDual CPositive loPositive (tinyBand L B σ) norms
    _ ≤ (Real.exp (H / 2) / lo) * (2 * g) * (2 / X ^ h) :=
      mul_le_mul_of_nonneg_left ratio
        (mul_nonneg (div_nonneg (Real.exp_nonneg _) loPositive.le)
          (mul_nonneg zero_le_two (shellRadius_positive P).le))
    _ = (4 * (g / lo) * Real.exp (H / 2)) * (1 / X ^ h) := by ring
    _ ≤ (4 * (H / σ ^ 10) * Real.exp (H / 2)) * σ ^ (4 * h) := by
      have gPositive : 0 < g := shellRadius_positive P
      apply mul_le_mul _ decay (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left radiusOverFloor (by norm_num))
        (Real.exp_nonneg _)
    _ = (4 * H * Real.exp (H / 2)) * σ ^ (4 * h - 10) := by
      rw [σPower]
      field_simp [P.sigmaPositive.ne']
    _ ≤ (4 * H * Real.exp (H / 2)) * (1024 * Real.exp (-(2 * H))) :=
      mul_le_mul_of_nonneg_left decaysFast (by positivity)
    _ ≤ (4 * Real.exp H * Real.exp (H / 2)) * (1024 * Real.exp (-(2 * H))) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rankExp (by norm_num))
          (Real.exp_nonneg _)) (by positivity)
    _ = 4096 * Real.exp (-(H / 2)) := by
      calc
        _ = 4096 * (Real.exp H * Real.exp (H / 2) * Real.exp (-(2 * H))) := by ring
        _ = 4096 * Real.exp (H + H / 2 - 2 * H) := by rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]
        _ = _ := by rw [show H + H / 2 - 2 * H = -(H / 2) by ring]
    _ ≤ _ := exp_decay_le_shell_quarter hLargeR (by norm_num) (by norm_num) (by norm_num)

/-- The source's inclusive shell (g/2≤\|v\|≤2g). -/
def goodShell (L : Submodule ℤ E) (B : ℝ) : Set (NonzeroPoint L) :=
  {v | shellRadius (Module.finrank ℝ E) B / 2 ≤ ‖(v.1 : E)‖ ∧
       ‖(v.1 : E)‖ ≤ 2 * shellRadius (Module.finrank ℝ E) B}

/-- Covering an event by the union of two events bounds its actual mass. -/
theorem eventMass_cover_le (L : Submodule ℤ E) [DiscreteTopology L] [Nontrivial L]
    {B : ℝ} (BPositive : 0 < B) {A C D : Set (NonzeroPoint L)} (cover : A ⊆ C ∪ D) :
    eventMass L B A ≤ eventMass L B C + eventMass L B D := by
  let p := sampleProbability (L := L) B
  have pointwise (v : NonzeroPoint L) : A.indicator p v ≤ C.indicator p v + D.indicator p v := by
    by_cases hv : v ∈ A
    · rw [Set.indicator_of_mem hv]
      rcases cover hv with hc | hd
      · rw [Set.indicator_of_mem hc]
        exact le_add_of_nonneg_right (eventWeight_nonneg L B D v)
      · rw [Set.indicator_of_mem hd]
        exact le_add_of_nonneg_left (eventWeight_nonneg L B C v)
    · rw [Set.indicator_of_notMem hv]
      exact add_nonneg (eventWeight_nonneg L B C v) (eventWeight_nonneg L B D v)
  have Csum := eventWeight_summable L BPositive C
  have Dsum := eventWeight_summable L BPositive D
  calc
    _ ≤ ∑' v : NonzeroPoint L, (C.indicator p v + D.indicator p v) :=
      (eventWeight_summable L BPositive A).tsum_le_tsum pointwise (Csum.add Dsum)
    _ = _ := Csum.tsum_add Dsum

variable [MeasurableSpace E] [BorelSpace E]

/-- The actual failure probability of the inclusive shell is at most
3/(4h), using three finite quarters: upper tail, dyadic lower bands, and
the tiny-radius event. -/
theorem eventMass_shell_failure_le (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {σ B s : ℝ} (P : PeelScales (Module.finrank ℝ E) σ B s)
    (massL : theta L σ 0 ≤ 2) (massDual : theta (integralDual L) σ 0 ≤ 2) :
    eventMass L B (goodShell L B)ᶜ ≤ 3 / (4 * (Module.finrank ℝ E : ℝ)) := by
  have hPositive : 0 < Module.finrank ℝ E := (by decide : 0 < 8192).trans_le P.rankLarge
  have : Nontrivial L := nontrivial_of_finrank_pos
    (show 0 < Module.finrank ℤ L by rw [ZLattice.rank ℝ L]; exact hPositive)
  let h := Module.finrank ℝ E
  let upper : Set (NonzeroPoint L) := {v | 2 * shellRadius h B < ‖(v.1 : E)‖}
  have cover : (goodShell L B)ᶜ ⊆ lowerTail L B ∪ upper := by
    intro v hv
    change ¬ (shellRadius h B / 2 ≤ ‖(v.1 : E)‖ ∧ ‖(v.1 : E)‖ ≤ 2 * shellRadius h B) at hv
    by_cases inside : shellRadius h B / 2 ≤ ‖(v.1 : E)‖
    · exact Or.inr (lt_of_not_ge (fun hu => hv ⟨inside, hu⟩))
    · exact Or.inl (lt_of_not_ge inside)
  have widthProd : 2 ≤ B * σ :=
    (by linarith only [P.rank_real_large] : (2 : ℝ) ≤ (h : ℝ)).trans (rank_le_width_product P)
  obtain ⟨J, large, small⟩ := exists_dyadic_cut widthProd
  have lower := eventMass_lower_cover L P small
  have bands := eventMass_lowerBand_sum_le L P massDual large
  have tiny := eventMass_tinyBand_le L P massL massDual
  have upperLe : eventMass L B upper ≤ 1 / (4 * (h : ℝ)) := winding_upperTail_le L P massDual
  calc
    _ ≤ eventMass L B (lowerTail L B) + eventMass L B upper :=
      eventMass_cover_le L P.B_positive cover
    _ ≤ (1 / (4 * (h : ℝ)) + 1 / (4 * (h : ℝ))) + 1 / (4 * (h : ℝ)) :=
      add_le_add (lower.trans (add_le_add bands tiny)) upperLe
    _ = _ := by ring

end KiwiLean.R189.WindingShell
