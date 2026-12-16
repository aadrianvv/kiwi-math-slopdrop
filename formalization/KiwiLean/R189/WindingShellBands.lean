import KiwiLean.R189.WindingShellCore

/-!
# Finite dyadic bands for the lower sampling tail

The inverse norm is bounded on each comparable-radius band, not uniformly
over all small vectors. Scale count and band covering are proved by the
first crossing of successive powers of two. Source: PROOF.md:136–149.
-/

noncomputable section

open Set Module MeasureTheory
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.WindingExpectation KiwiLean.R189.WindingOutsideScales
open KiwiLean.R189.WindingContractionArithmetic KiwiLean.R189.WindingShellCore

namespace KiwiLean.R189.WindingShellBands

/-- Use the last dyadic width for which the reciprocal dual width is
small. The next dyadic width crosses the bound strictly. -/
theorem exists_dyadic_cut {T : ℝ} (twoLe : 2 ≤ T) :
    ∃ J : ℕ, (2 : ℝ) ^ J ≤ T ∧ T < (2 : ℝ) ^ (J + 1) := by
  classical
  have existsCross : ∃ j : ℕ, T < (2 : ℝ) ^ (j + 1) := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt T (by norm_num : (1 : ℝ) < 2)
    exact ⟨j, hj.trans_le (pow_le_pow_right₀ one_le_two (Nat.le_succ j))⟩
  let J := Nat.find existsCross
  have upper : T < (2 : ℝ) ^ (J + 1) := Nat.find_spec existsCross
  have JPos : 0 < J := by
    by_contra h
    have zero : J = 0 := by omega
    rw [zero] at upper
    norm_num at upper
    linarith only [upper, twoLe]
  have predEq : (J - 1) + 1 = J := by omega
  have minimal := Nat.find_min existsCross (show J - 1 < Nat.find existsCross by
    change J - 1 < J
    omega)
  rw [predEq] at minimal
  exact ⟨J, le_of_not_gt minimal, upper⟩

/-- A first dyadic lower endpoint below r gives its actual band.
The lower endpoint is strict and the upper endpoint is inclusive. -/
theorem exists_lower_band {g r : ℝ} {J : ℕ}
    (small : r < g / 2) (beyondCut : g / (2 : ℝ) ^ (J + 1) < r) :
    ∃ j ∈ Finset.Icc 1 J, g / (2 : ℝ) ^ (j + 1) < r ∧ r ≤ g / (2 : ℝ) ^ j := by
  classical
  have existsBelow : ∃ j : ℕ, g / (2 : ℝ) ^ (j + 1) < r := ⟨J, beyondCut⟩
  let j := Nat.find existsBelow
  have jLe : j ≤ J := Nat.find_min' existsBelow beyondCut
  have lower : g / (2 : ℝ) ^ (j + 1) < r := Nat.find_spec existsBelow
  have positive : 1 ≤ j := by
    by_contra h
    have zero : j = 0 := by omega
    rw [zero] at lower
    norm_num at lower
    linarith only [lower, small]
  have predEq : (j - 1) + 1 = j := by omega
  have minimal := Nat.find_min existsBelow (show j - 1 < Nat.find existsBelow by
    change j - 1 < j
    omega)
  rw [predEq] at minimal
  exact ⟨j, Finset.mem_Icc.mpr ⟨positive, jLe⟩, lower, le_of_not_gt minimal⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The part of the lower tail with norm between successive dyadic radii. -/
def lowerBand (L : Submodule ℤ E) (B : ℝ) (j : ℕ) : Set (NonzeroPoint L) :=
  {v | shellRadius (Module.finrank ℝ E) B / (2 : ℝ) ^ (j + 1) < ‖(v.1 : E)‖ ∧
    ‖(v.1 : E)‖ ≤ shellRadius (Module.finrank ℝ E) B / (2 : ℝ) ^ j}

/-- Everything below the last radius is bounded separately using the true
minimum norm at width σ. -/
def tinyBand (L : Submodule ℤ E) (B σ : ℝ) : Set (NonzeroPoint L) :=
  {v | ‖(v.1 : E)‖ ≤ shellRadius (Module.finrank ℝ E) B / (B * σ)}

/-- The strict lower failure event for the inclusive shell. -/
def lowerTail (L : Submodule ℤ E) (B : ℝ) : Set (NonzeroPoint L) :=
  {v | ‖(v.1 : E)‖ < shellRadius (Module.finrank ℝ E) B / 2}

def bandRatio (h : ℕ) : ℝ := 1 / (2 : ℝ) ^ (h - 1)

theorem bandRatio_pow_eq {h j : ℕ} (hPositive : 0 < h) :
    bandRatio h ^ j = (2 : ℝ) ^ j / ((2 : ℝ) ^ j) ^ h := by
  have hPred : h - 1 + 1 = h := by omega
  have expansion : ((2 : ℝ) ^ j) ^ h = ((2 : ℝ) ^ j) ^ (h - 1) * (2 : ℝ) ^ j := by
    conv_lhs => rw [← hPred]
    rw [pow_succ]
  have innerPower : ((2 : ℝ) ^ j) ^ (h - 1) = (2 : ℝ) ^ ((h - 1) * j) := by
    rw [← pow_mul, Nat.mul_comm j (h - 1)]
  rw [bandRatio, div_pow, one_pow, expansion, innerPower, ← pow_mul]
  field_simp [pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- On a norm-capped set whose members have positive norm at least lo,
bound the actual event mass by the count at width C and reciprocal lo. -/
theorem eventMass_le_capped_gaussian (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] [Nontrivial L] {σ B s C lo : ℝ}
    (P : PeelScales (Module.finrank ℝ E) σ B s)
    (massDual : theta (integralDual L) σ 0 ≤ 2) (CPositive : 0 < C) (loPositive : 0 < lo)
    (A : Set (NonzeroPoint L))
    (norms : ∀ v ∈ A, lo ≤ ‖(v.1 : E)‖ ∧ ‖(v.1 : E)‖ ≤ C * peelRadius (Module.finrank ℝ E : ℝ)) :
    eventMass L B A ≤ (Real.exp ((Module.finrank ℝ E : ℝ) / 2) / lo) *
      (2 * shellRadius (Module.finrank ℝ E) B) * (theta L C 0 / theta L B 0) := by
  refine eventMass_le_gaussian L P massDual CPositive (by positivity) A fun v hv => ?_
  have hvNorm := norms v hv
  have exponentNonpositive : -(Real.pi / B ^ 2) * ‖(v.1 : E)‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)
  have actualLe : widthWeight B v.1 ≤ 1 := Real.exp_le_one_iff.mpr exponentNonpositive
  have countBound : 1 ≤ Real.exp ((Module.finrank ℝ E : ℝ) / 2) * widthWeight C v.1 :=
    weight_from_radius_le L (Nat.cast_nonneg _) CPositive v.1 hvNorm.2
  calc
    _ ≤ 1 / ‖(v.1 : E)‖ := div_le_div_of_nonneg_right actualLe (norm_nonneg _)
    _ ≤ 1 / lo := div_le_div_of_nonneg_left zero_le_one loPositive hvNorm.1
    _ ≤ (Real.exp ((Module.finrank ℝ E : ℝ) / 2) * widthWeight C v.1) / lo :=
      div_le_div_of_nonneg_right countBound loPositive.le
    _ = _ := by ring

/-- Each dyadic norm band pays (8 e^{h/2} (2^{1-h})^j) in actual
probability. Only bands with (2^j/B≤σ) are included. -/
theorem eventMass_lowerBand_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] [Nontrivial L] {σ B s : ℝ}
    (P : PeelScales (Module.finrank ℝ E) σ B s)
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
  have gPositive : 0 < g := shellRadius_positive P
  have loPositive : 0 < lo := div_pos gPositive (by positivity)
  have CPositive : 0 < C := div_pos P.B_positive XPositive
  have useful (v : NonzeroPoint L) (hv : v ∈ lowerBand L B j) :
      lo ≤ ‖(v.1 : E)‖ ∧ ‖(v.1 : E)‖ ≤ C * peelRadius H := by
    change g / (2 : ℝ) ^ (j + 1) < ‖(v.1 : E)‖ ∧ ‖(v.1 : E)‖ ≤ g / X at hv
    refine ⟨?_, hv.2.trans_eq ?_⟩
    · simpa only [lo, X, pow_succ, mul_comm (2 : ℝ)] using hv.1.le
    · unfold g shellRadius C
      ring
  have ratioLe : theta L C 0 / theta L B 0 ≤ 2 / X ^ h :=
    shell_theta_ratio_le L P.B_positive XPositive massDual
      ((div_le_iff₀ P.B_positive).mpr (width.trans_eq (mul_comm _ _)))
  have hPositive : 0 < h := (by decide : 0 < 8192).trans_le P.rankLarge
  calc
    _ ≤ (Real.exp (H / 2) / lo) * (2 * g) * (theta L C 0 / theta L B 0) :=
      eventMass_le_capped_gaussian L P massDual CPositive loPositive (lowerBand L B j) useful
    _ ≤ (Real.exp (H / 2) / lo) * (2 * g) * (2 / X ^ h) :=
      mul_le_mul_of_nonneg_left ratioLe (by positivity)
    _ = (8 * Real.exp (H / 2)) * (X / X ^ h) := by
      unfold lo
      field_simp [XPositive.ne', gPositive.ne']
      ring
    _ = _ := by rw [bandRatio_pow_eq hPositive]

/-- Actual lower-tail event mass is bounded by a finite sum of bands
and the tiny event. This uses an explicit finite cover, not an assumed
partition of lattice vectors. -/
theorem eventMass_lower_cover (L : Submodule ℤ E)
    [DiscreteTopology L] [Nontrivial L] {σ B s : ℝ}
    (P : PeelScales (Module.finrank ℝ E) σ B s) {J : ℕ} (cut : B * σ < (2 : ℝ) ^ (J + 1)) :
    eventMass L B (lowerTail L B) ≤
      (∑ j ∈ Finset.Icc 1 J, eventMass L B (lowerBand L B j)) + eventMass L B (tinyBand L B σ) := by
  let h := Module.finrank ℝ E
  let g := shellRadius h B
  let p := sampleProbability (L := L) B
  let S := Finset.Icc 1 J
  let term (j : ℕ) := (lowerBand L B j).indicator p
  let tiny := (tinyBand L B σ).indicator p
  have gPositive : 0 < g := shellRadius_positive P
  have sumSummable (F : Finset ℕ) : Summable fun v : NonzeroPoint L => ∑ j ∈ F, term j v := by
    classical
    induction F using Finset.induction_on with
    | empty => simp
    | insert j F hj ih =>
        simpa only [Finset.sum_insert hj] using
          (eventWeight_summable L P.B_positive (lowerBand L B j)).add ih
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
          (div_le_div_of_nonneg_left gPositive.le (mul_pos P.B_positive P.sigmaPositive) cut.le).trans_lt beyondTiny
        obtain ⟨j, hj, hjBand⟩ := exists_lower_band small beyondCut
        have oneLe : p v ≤ ∑ k ∈ S, term k v := by
          rw [← Set.indicator_of_mem (show v ∈ lowerBand L B j from hjBand) p]
          exact Finset.single_le_sum (fun k _ => eventWeight_nonneg L B (lowerBand L B k) v) hj
        exact oneLe.trans (le_add_of_nonneg_right (eventWeight_nonneg L B (tinyBand L B σ) v))
    · rw [Set.indicator_of_notMem small]
      exact add_nonneg
        (Finset.sum_nonneg fun j _ => eventWeight_nonneg L B (lowerBand L B j) v)
        (eventWeight_nonneg L B (tinyBand L B σ) v)
  have tinySummable : Summable tiny := eventWeight_summable L P.B_positive _
  calc
    _ ≤ ∑' v : NonzeroPoint L, ((∑ j ∈ S, term j v) + tiny v) :=
      (eventWeight_summable L P.B_positive _).tsum_le_tsum pointwise ((sumSummable S).add tinySummable)
    _ = _ := by
      rw [(sumSummable S).tsum_add tinySummable,
        Summable.tsum_finsetSum (fun j _ => eventWeight_summable L P.B_positive (lowerBand L B j))]
      rfl

/-- Finite positive dyadic powers sum to at most twice the first term
when the common ratio is at most one half. -/
theorem geometric_positive_sum_le {q : ℝ} (qNonnegative : 0 ≤ q) (qHalf : q ≤ 1 / 2)
    (J : ℕ) : (∑ j ∈ Finset.Icc 1 J, q ^ j) ≤ 2 * q := by
  have qLt : q < 1 := qHalf.trans_lt (by norm_num)
  have base : Summable fun j : ℕ => q ^ j :=
    summable_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg qNonnegative])
  let f : ℕ → ℝ := fun j => if j = 0 then 0 else q ^ j
  have fNonnegative (j : ℕ) : 0 ≤ f j := by
    unfold f
    split <;> positivity
  have fLe (j : ℕ) : f j ≤ q ^ j := by
    unfold f
    split
    · exact pow_nonneg qNonnegative _
    · exact le_rfl
  have fSummable : Summable f := base.of_nonneg_of_le fNonnegative fLe
  have comparison : (∑ j ∈ Finset.Icc 1 J, q ^ j) ≤ ∑' j : ℕ, f j := by
    calc
      _ = ∑ j ∈ Finset.Icc 1 J, f j := by
        apply Finset.sum_congr rfl
        intro j hj
        have jnz : j ≠ 0 := by have h := (Finset.mem_Icc.mp hj).1; omega
        simp only [f, ite_eq_right jnz]
      _ ≤ _ := fSummable.sum_le_tsum _ (fun j _ => fNonnegative j)
  have geom := base.tsum_eq_add_tsum_ite 0
  change (∑' j : ℕ, q ^ j) = q ^ (0 : ℕ) + ∑' j : ℕ, f j at geom
  rw [tsum_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg qNonnegative]), pow_zero] at geom
  have cost : (1 - q)⁻¹ - 1 ≤ 2 * q := by
    have positive : 0 < 1 - q := sub_pos.mpr qLt
    calc
      _ = q / (1 - q) := by field_simp [positive.ne']; ring
      _ ≤ q / (1 / 2 : ℝ) := div_le_div_of_nonneg_left qNonnegative (by norm_num) (by linarith)
      _ = _ := by ring
  exact comparison.trans (by linarith only [geom, cost])

/-- All active lower dyadic bands combined cost at most a quarter of
the inverse-rank budget. The tiny band is not included. -/
theorem eventMass_lowerBand_sum_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] [Nontrivial L] {σ B s : ℝ}
    (P : PeelScales (Module.finrank ℝ E) σ B s)
    (massDual : theta (integralDual L) σ 0 ≤ 2) {J : ℕ} (width : (2 : ℝ) ^ J ≤ B * σ) :
    (∑ j ∈ Finset.Icc 1 J, eventMass L B (lowerBand L B j)) ≤ 1 / (4 * (Module.finrank ℝ E : ℝ)) := by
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
  change (∑ j ∈ Finset.Icc 1 J, eventMass L B (lowerBand L B j)) ≤ 1 / (4 * H)
  calc
    _ ≤ ∑ j ∈ Finset.Icc 1 J, (8 * Real.exp (H / 2)) * q ^ j :=
      Finset.sum_le_sum fun j hj => eventMass_lowerBand_le L P massDual j
        ((pow_le_pow_right₀ one_le_two (Finset.mem_Icc.mp hj).2 : (2 : ℝ) ^ j ≤ _).trans width)
    _ = (8 * Real.exp (H / 2)) * ∑ j ∈ Finset.Icc 1 J, q ^ j := (Finset.mul_sum _ _ _).symm
    _ ≤ (8 * Real.exp (H / 2)) * (2 * q) :=
      mul_le_mul_of_nonneg_left (geometric_positive_sum_le qNonnegative qHalf J) (by positivity)
    _ = 32 * Real.exp (H / 2 - H * Real.log 2) := by
      rw [qFormula, Real.exp_sub, Real.exp_neg]
      ring
    _ ≤ 32 * Real.exp (-(H / 10)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr exponent) (by norm_num)
    _ ≤ _ := exp_decay_le_shell_quarter P.rank_real_large (by norm_num) (by norm_num) (by norm_num)

end KiwiLean.R189.WindingShellBands
