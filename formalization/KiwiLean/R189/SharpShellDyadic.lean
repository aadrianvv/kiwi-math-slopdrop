import KiwiLean.R189.SharpShellCore

/-!
# R189 small peels: actual lower dyadic shell bands

This is the lower dyadic shell argument of SMALL-PEELS.md §1.1,
before the terminal tiny-width event. It uses the actual sharp
sampling normalization and the real dual mass. Only the included
bands with 2^j≤Bσ contribute; the uncovered radii lie in the
separate tiny event. The finite geometric series keeps its true
exponential margin, rather than the coarse 1/(4H) bound.
-/

noncomputable section

open MeasureTheory Module Set
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.GaussianMoment KiwiLean.R189.WindingExpectation
open KiwiLean.R189.WindingContractionArithmetic KiwiLean.R189.WindingShellCore
open KiwiLean.R189.WindingShellBands KiwiLean.R189.SharpShellCore

namespace KiwiLean.R189.SharpShellDyadic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Actual one-band cost at the true Gaussian width B/2^j. -/
theorem sharp_lower_band_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] [Nontrivial L] {σ B : ℝ}
    (P : ShellScales (Module.finrank ℝ E) σ B)
    (massDual : theta (integralDual L) σ 0 ≤ 2) (j : ℕ) (width : (2 : ℝ) ^ j ≤ B * σ) :
    eventMass L B (lowerBand L B j) ≤ 8 * Real.exp ((Module.finrank ℝ E : ℝ) / 2) *
      bandRatio (Module.finrank ℝ E) ^ j := by
  let h := Module.finrank ℝ E
  let H : ℝ := h
  let g := shellRadius h B
  let X := (2 : ℝ) ^ j
  let C := B / X
  let lo := g / (2 * X)
  have XPositive : 0 < X := pow_pos zero_lt_two _
  have gPositive : 0 < g := P.radius_positive
  have loPositive : 0 < lo := div_pos gPositive (by positivity)
  have CPositive : 0 < C := div_pos P.bPositive XPositive
  have useful (v : NonzeroPoint L) (hv : v ∈ lowerBand L B j) :
      lo ≤ ‖(v.1 : E)‖ ∧ ‖(v.1 : E)‖ ≤ C * peelRadius H := by
    change g / (2 : ℝ) ^ (j + 1) < ‖(v.1 : E)‖ ∧ ‖(v.1 : E)‖ ≤ g / X at hv
    refine ⟨?_, hv.2.trans_eq ?_⟩
    · simpa only [lo, X, pow_succ, mul_comm (2 : ℝ)] using hv.1.le
    · unfold g shellRadius C
      ring
  have ratioLe : theta L C 0 / theta L B 0 ≤ 2 / X ^ h :=
    shell_theta_ratio_le L P.bPositive XPositive massDual
      ((div_le_iff₀ P.bPositive).mpr (width.trans_eq (mul_comm _ _)))
  have hPositive : 0 < h := (by decide : 0 < 8192).trans_le P.rankLarge
  calc
    _ ≤ (Real.exp (H / 2) / lo) * (2 * g) * (theta L C 0 / theta L B 0) :=
      sharp_eventMass_le_capped_gaussian L P massDual CPositive loPositive (lowerBand L B j) useful
    _ ≤ (Real.exp (H / 2) / lo) * (2 * g) * (2 / X ^ h) :=
      mul_le_mul_of_nonneg_left ratioLe (by positivity)
    _ = (8 * Real.exp (H / 2)) * (X / X ^ h) := by
      unfold lo
      field_simp [XPositive.ne', gPositive.ne']
      ring
    _ = _ := by rw [bandRatio_pow_eq hPositive]

/-- The genuine lower-tail event is covered by finitely many bands
and the terminal tiny event. -/
theorem sharp_lower_cover (L : Submodule ℤ E)
    [DiscreteTopology L] [Nontrivial L] {σ B : ℝ}
    (P : ShellScales (Module.finrank ℝ E) σ B) {J : ℕ} (cut : B * σ < (2 : ℝ) ^ (J + 1)) :
    eventMass L B (lowerTail L B) ≤
      (∑ j ∈ Finset.Icc 1 J, eventMass L B (lowerBand L B j)) + eventMass L B (tinyBand L B σ) := by
  let h := Module.finrank ℝ E
  let g := shellRadius h B
  let p := sampleProbability (L := L) B
  let S := Finset.Icc 1 J
  let term (j : ℕ) := (lowerBand L B j).indicator p
  let tiny := (tinyBand L B σ).indicator p
  have gPositive : 0 < g := P.radius_positive
  have sumSummable (F : Finset ℕ) : Summable fun v : NonzeroPoint L => ∑ j ∈ F, term j v := by
    classical
    induction F using Finset.induction_on with
    | empty => simp
    | insert j F hj ih =>
        simpa only [Finset.sum_insert hj] using
          (eventWeight_summable L P.bPositive (lowerBand L B j)).add ih
  have pointwise (v : NonzeroPoint L) :
      (lowerTail L B).indicator p v ≤ (∑ j ∈ S, term j v) + tiny v := by
    classical
    by_cases small : v ∈ lowerTail L B
    · rw [Set.indicator_of_mem small]
      by_cases smallTiny : v ∈ tinyBand L B σ
      · rw [show tiny v = p v from Set.indicator_of_mem smallTiny _]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => eventWeight_nonneg L B (lowerBand L B j) v)
      · have beyondTiny : g / (B * σ) < ‖(v.1 : E)‖ := lt_of_not_ge smallTiny
        have beyondCut : g / (2 : ℝ) ^ (J + 1) < ‖(v.1 : E)‖ :=
          (div_le_div_of_nonneg_left gPositive.le (mul_pos P.bPositive P.sigmaPositive) cut.le).trans_lt beyondTiny
        obtain ⟨j, hj, hjBand⟩ := exists_lower_band small beyondCut
        have oneLe : p v ≤ ∑ k ∈ S, term k v := by
          rw [← Set.indicator_of_mem (show v ∈ lowerBand L B j from hjBand) p]
          exact Finset.single_le_sum (fun k _ => eventWeight_nonneg L B (lowerBand L B k) v) hj
        exact oneLe.trans (le_add_of_nonneg_right (eventWeight_nonneg L B (tinyBand L B σ) v))
    · rw [Set.indicator_of_notMem small]
      exact add_nonneg
        (Finset.sum_nonneg fun j _ => eventWeight_nonneg L B (lowerBand L B j) v)
        (eventWeight_nonneg L B (tinyBand L B σ) v)
  have tinySummable : Summable tiny := eventWeight_summable L P.bPositive _
  calc
    _ ≤ ∑' v : NonzeroPoint L, ((∑ j ∈ S, term j v) + tiny v) :=
      (eventWeight_summable L P.bPositive _).tsum_le_tsum pointwise ((sumSummable S).add tinySummable)
    _ = _ := by
      rw [(sumSummable S).tsum_add tinySummable,
        Summable.tsum_finsetSum (fun j _ => eventWeight_summable L P.bPositive (lowerBand L B j))]
      rfl

/-- The entire finite dyadic shell contribution is exponentially small. -/
theorem sharp_lower_bands_sum_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] [Nontrivial L] {σ B : ℝ}
    (P : ShellScales (Module.finrank ℝ E) σ B)
    (massDual : theta (integralDual L) σ 0 ≤ 2) {J : ℕ} (width : (2 : ℝ) ^ J ≤ B * σ) :
    (∑ j ∈ Finset.Icc 1 J, eventMass L B (lowerBand L B j)) ≤ 32 * Real.exp (-((Module.finrank ℝ E : ℝ) / 10)) := by
  let h := Module.finrank ℝ E
  let H : ℝ := h
  let q := bandRatio h
  have qNonnegative : 0 ≤ q := by unfold q bandRatio; positivity
  have hPred : h - 1 + 1 = h := by
    have large : 8192 ≤ h := P.rankLarge
    omega
  have qHalf : q ≤ 1 / 2 := by
    have large : 8192 ≤ h := P.rankLarge
    have step : 1 ≤ h - 1 := by omega
    have lePower : (2 : ℝ) ≤ (2 : ℝ) ^ (h - 1) := by
      simpa only [pow_one] using (pow_le_pow_right₀ one_le_two step : (2 : ℝ) ^ 1 ≤ _)
    exact div_le_div_of_nonneg_left zero_le_one zero_lt_two lePower
  have qFormula : q = 2 * Real.exp (-(H * Real.log 2)) := calc
    _ = 2 / (2 : ℝ) ^ h := by
      have expanded : (2 : ℝ) ^ h = (2 : ℝ) ^ (h - 1) * 2 := by rw [← pow_succ, hPred]
      unfold q bandRatio
      rw [expanded]
      field_simp [pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]
    _ = _ := by
      have exponentOrder : -(H * Real.log 2) = -(Real.log 2 * (h : ℝ)) := by unfold H; ring
      rw [exponentOrder, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.exp_neg]
      ring
  have logLower : (3 / 5 : ℝ) ≤ Real.log 2 :=
    (show (3 / 5 : ℝ) ≤ 0.6931471803 by norm_num).trans Real.log_two_gt_d9.le
  have exponent : H / 2 - H * Real.log 2 ≤ -(H / 10) := by
    have b := mul_le_mul_of_nonneg_left logLower (show 0 ≤ H from Nat.cast_nonneg _)
    linarith only [b]
  change (∑ j ∈ Finset.Icc 1 J, eventMass L B (lowerBand L B j)) ≤ 32 * Real.exp (-(H / 10))
  calc
    _ ≤ ∑ j ∈ Finset.Icc 1 J, (8 * Real.exp (H / 2)) * q ^ j :=
      Finset.sum_le_sum fun j hj => sharp_lower_band_le L P massDual j
        ((pow_le_pow_right₀ one_le_two (Finset.mem_Icc.mp hj).2 : (2 : ℝ) ^ j ≤ _).trans width)
    _ = (8 * Real.exp (H / 2)) * ∑ j ∈ Finset.Icc 1 J, q ^ j := (Finset.mul_sum _ _ _).symm
    _ ≤ (8 * Real.exp (H / 2)) * (2 * q) :=
      mul_le_mul_of_nonneg_left (geometric_positive_sum_le qNonnegative qHalf J) (by positivity)
    _ = 32 * Real.exp (H / 2 - H * Real.log 2) := by
      rw [qFormula, Real.exp_sub, Real.exp_neg]
      ring
    _ ≤ 32 * Real.exp (-(H / 10)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr exponent) (by norm_num)

end KiwiLean.R189.SharpShellDyadic
