module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.FunProp
public import KiwiLean.R189.WindingMassComparison

@[expose] public section

/-!
# R189: the small-X rational-window measure estimate

If a nonzero integer pair has X≤Y, its denominator satisfies |q|≤Y
and its displacement satisfies |p-τq|≤Ys/B. When Ys/B<1 the
denominator cannot vanish. Change sign to make q positive.
In the unit window |τ|≤1/2 this implies |p|≤q.

There are at most Y integer denominators. Each positive q has at
most 2q+1≤3q possible numerators, each giving an interval of length
2Ys/(qB). Subadditivity gives the explicit measure bound 6Y²s/B.
-/

namespace KiwiLean.R189.WindingRationalWindows

open Set MeasureTheory
open KiwiLean.R189.WindingMassComparison
open scoped ENNReal

noncomputable section

local notation "leftEnd" => (-(1 / 2) : ℝ)
local notation "rightEnd" => (1 / 2 : ℝ)

/-- The sublevel set for the least nonzero-pair X, expressed by its
witness; attainment of a minimum is not needed for this measure bound. -/
def smallXWindow (B s Y : ℝ) : Set ℝ :=
  {τ | τ ∈ Icc leftEnd rightEnd ∧
    ∃ q p : ℤ, (q ≠ 0 ∨ p ≠ 0) ∧ windingScale B s τ q p ≤ Y}

theorem windingScale_continuous (B s : ℝ) (q p : ℤ) :
    Continuous (fun τ => windingScale B s τ q p) := by
  unfold windingScale
  fun_prop

theorem measurable_smallXWindow (B s Y : ℝ) : MeasurableSet (smallXWindow B s Y) := by
  have repr : smallXWindow B s Y = Icc leftEnd rightEnd ∩
      ⋃ q : ℤ, ⋃ p : ℤ, {τ | (q ≠ 0 ∨ p ≠ 0) ∧ windingScale B s τ q p ≤ Y} := by
    ext τ
    simp only [smallXWindow, mem_inter_iff, mem_iUnion, mem_ofPred_eq]
  rw [repr]
  refine measurableSet_Icc.inter (MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun p => ?_)
  by_cases h : q ≠ 0 ∨ p ≠ 0
  · simpa only [h, true_and] using
      (isClosed_le (windingScale_continuous B s q p) continuous_const).measurableSet
  · simp [h]

/-- Read each nonnegative square in the exact definition of X. -/
theorem windingScale_components_le {B s τ Y : ℝ} (BPositive : 0 < B) (sPositive : 0 < s)
    (YNonneg : 0 ≤ Y) {q p : ℤ} (scaleLe : windingScale B s τ q p ≤ Y) :
    |(q : ℝ)| ≤ Y ∧ |(p : ℝ) - τ * (q : ℝ)| ≤ Y * s / B := by
  have scaleNonnegative : 0 ≤ windingScale B s τ q p := Real.sqrt_nonneg _
  have squareLe := (sq_le_sq₀ scaleNonnegative YNonneg).mpr scaleLe
  rw [windingScale_sq] at squareLe
  let d := (p : ℝ) - τ * (q : ℝ)
  have qSquare : (q : ℝ) ^ 2 ≤ Y ^ 2 :=
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg (B / s)) (sq_nonneg d))).trans squareLe
  have dSquare : (B / s) ^ 2 * d ^ 2 ≤ Y ^ 2 :=
    (le_add_of_nonneg_left (sq_nonneg (q : ℝ))).trans squareLe
  have coefficientPositive := div_pos BPositive sPositive
  have scaledD : (B / s) * |d| ≤ Y := by
    apply (sq_le_sq₀ (mul_nonneg coefficientPositive.le (abs_nonneg d)) YNonneg).mp
    rw [mul_pow, sq_abs]
    exact dSquare
  refine ⟨(sq_le_sq₀ (abs_nonneg (q : ℝ)) YNonneg).mp (by rwa [sq_abs]), ?_⟩
  have dAbs : |d| ≤ Y / (B / s) := (le_div_iff₀ coefficientPositive).mpr
    (by simpa only [mul_comm] using scaledD)
  rwa [div_div_eq_mul_div] at dAbs

/-- Reject a zero denominator and choose the sign with q positive. -/
theorem positive_denominator_candidate {B s τ Y : ℝ}
    (BPositive : 0 < B) (sPositive : 0 < s) (YNonneg : 0 ≤ Y)
    (radiusSmall : Y * s / B < 1) {q p : ℤ} (nonzero : q ≠ 0 ∨ p ≠ 0)
    (scaleLe : windingScale B s τ q p ≤ Y) :
    ∃ q' p' : ℤ, 1 ≤ q' ∧ (q' : ℝ) ≤ Y ∧ |(p' : ℝ) - τ * (q' : ℝ)| ≤ Y * s / B := by
  obtain ⟨qAbs, displacement⟩ := windingScale_components_le BPositive sPositive YNonneg scaleLe
  have qNonzero : q ≠ 0 := by
    intro qZero
    have pNonzero : p ≠ 0 := nonzero.resolve_left (fun h => h qZero)
    have pAtLeastOne : (1 : ℝ) ≤ |(p : ℝ)| := by exact_mod_cast Int.one_le_abs pNonzero
    have pTooSmall : |(p : ℝ)| ≤ Y * s / B := by
      simpa only [qZero, Int.cast_zero, mul_zero, sub_zero] using displacement
    exact (not_le_of_gt radiusSmall) (pAtLeastOne.trans pTooSmall)
  rcases lt_or_gt_of_ne qNonzero with qNegative | qPositive
  · have realNegative : (q : ℝ) < 0 := by exact_mod_cast qNegative
    refine ⟨-q, -p, by omega, ?_, ?_⟩
    · simpa only [Int.cast_neg, abs_of_neg realNegative] using qAbs
    · calc
        _ = |-((p : ℝ) - τ * (q : ℝ))| := by
          simp only [Int.cast_neg]
          congr 1
          ring
        _ ≤ _ := by simpa only [abs_neg] using displacement
  · have realPositive : 0 < (q : ℝ) := by exact_mod_cast qPositive
    exact ⟨q, p, by omega, by simpa only [abs_of_pos realPositive] using qAbs, displacement⟩

/-- The interval around p/q with radius δ/q. -/
def rationalCell (δ : ℝ) (q p : ℤ) : Set ℝ :=
  Icc (((p : ℝ) - δ) / (q : ℝ)) (((p : ℝ) + δ) / (q : ℝ))

private theorem displacement_mem_rationalCell {δ τ : ℝ} {q p : ℤ} (qOne : 1 ≤ q)
    (displacement : |(p : ℝ) - τ * (q : ℝ)| ≤ δ) : τ ∈ rationalCell δ q p := by
  have qPositive : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  obtain ⟨low, high⟩ := abs_le.mp displacement
  exact ⟨(div_le_iff₀ qPositive).mpr (by linarith only [high]),
    (le_div_iff₀ qPositive).mpr (by linarith only [low])⟩

/-- The numerator range in the unit window: |p|≤q. -/
theorem numerator_bounds {δ τ : ℝ} (radiusSmall : δ < 1)
    (τMem : τ ∈ Icc leftEnd rightEnd) {q p : ℤ} (qOne : 1 ≤ q)
    (displacement : |(p : ℝ) - τ * (q : ℝ)| ≤ δ) :
    -(q : ℤ) ≤ p ∧ p ≤ q := by
  have qNonnegative : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 0 ≤ q by omega)
  have τAbs : |τ| ≤ (1 / 2 : ℝ) := abs_le.mpr τMem
  have productBound : |τ * (q : ℝ)| ≤ (1 / 2 : ℝ) * (q : ℝ) := by
    rw [abs_mul, abs_of_nonneg qNonnegative]
    exact mul_le_mul_of_nonneg_right τAbs qNonnegative
  have pBound : |(p : ℝ)| ≤ δ + (1 / 2 : ℝ) * (q : ℝ) := by
    calc
      _ ≤ |(p : ℝ) - τ * (q : ℝ)| + |τ * (q : ℝ)| := by
        simpa only [sub_add_cancel] using abs_add_le ((p : ℝ) - τ * (q : ℝ)) (τ * (q : ℝ))
      _ ≤ _ := add_le_add displacement productBound
  have strict : |(p : ℝ)| < (q : ℝ) + 1 := by linarith only [pBound, qNonnegative, radiusSmall]
  have strictInt : |p| < q + 1 := by exact_mod_cast strict
  exact abs_le.mp (show |p| ≤ q by omega)

/-- Finite rational-cell cover of the small-X sublevel set. -/
theorem smallXWindow_subset_rationalCells {B s Y : ℝ} (BPositive : 0 < B)
    (sPositive : 0 < s) (YNonneg : 0 ≤ Y) (radiusSmall : Y * s / B < 1) :
    smallXWindow B s Y ⊆
      ⋃ q ∈ Finset.Icc (1 : ℤ) ⌊Y⌋, ⋃ p ∈ Finset.Icc (-q) q, rationalCell (Y * s / B) q p := by
  intro τ hτ
  obtain ⟨τMem, q, p, pairNonzero, scaleLe⟩ := hτ
  obtain ⟨q', p', qOne, qLe, displacement⟩ :=
    positive_denominator_candidate BPositive sPositive YNonneg radiusSmall pairNonzero scaleLe
  have qIn : q' ∈ Finset.Icc (1 : ℤ) ⌊Y⌋ := Finset.mem_Icc.mpr ⟨qOne, Int.le_floor.mpr qLe⟩
  have pIn : p' ∈ Finset.Icc (-q') q' :=
    Finset.mem_Icc.mpr (numerator_bounds radiusSmall τMem qOne displacement)
  exact mem_iUnion.2 ⟨q', mem_iUnion.2 ⟨qIn, mem_iUnion.2
    ⟨p', mem_iUnion.2 ⟨pIn, displacement_mem_rationalCell qOne displacement⟩⟩⟩⟩

private theorem rationalCell_real_measure {δ : ℝ} (δNonneg : 0 ≤ δ) {q : ℤ}
    (qOne : 1 ≤ q) (p : ℤ) :
    volume.real (rationalCell δ q p) = 2 * δ / (q : ℝ) := by
  have qPositive : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  unfold rationalCell
  rw [Real.volume_real_Icc_of_le (div_le_div_of_nonneg_right (by linarith only [δNonneg]) qPositive.le)]
  ring

private theorem denominator_card_le {Y : ℝ} (YOne : 1 ≤ Y) :
    ((Finset.Icc (1 : ℤ) ⌊Y⌋).card : ℝ) ≤ Y := by
  have oneLeFloor : (1 : ℤ) ≤ ⌊Y⌋ := Int.le_floor.mpr (by simpa using YOne)
  have cardInt : ((Finset.Icc (1 : ℤ) ⌊Y⌋).card : ℤ) = ⌊Y⌋ := by
    rw [Int.card_Icc_of_le (a := 1) (b := ⌊Y⌋) (by omega)]
    ring
  calc
    _ = (⌊Y⌋ : ℝ) := by exact_mod_cast cardInt
    _ ≤ _ := Int.floor_le Y

private theorem numerator_card_le {q : ℤ} (qOne : 1 ≤ q) :
    ((Finset.Icc (-q) q).card : ℝ) ≤ 3 * (q : ℝ) := by
  have cardInt : ((Finset.Icc (-q) q).card : ℤ) ≤ 3 * q := by
    rw [Int.card_Icc_of_le (a := -q) (b := q) (by omega)]
    omega
  exact_mod_cast cardInt

private theorem rationalCells_finite (δ : ℝ) (Q : Finset ℤ) :
    volume (⋃ q ∈ Q, ⋃ p ∈ Finset.Icc (-q) q, rationalCell δ q p) ≠ ∞ := by
  apply ne_of_lt
  refine (measure_biUnion_finset_le Q _).trans_lt (ENNReal.sum_lt_top.mpr fun q _ => ?_)
  exact (measure_biUnion_finset_le (Finset.Icc (-q) q) _).trans_lt
    (ENNReal.sum_lt_top.mpr fun p _ => by
      rw [rationalCell, Real.volume_Icc]
      exact ENNReal.ofReal_lt_top)

/-- The explicit version of the source's O(Y²s/B) window measure. -/
theorem smallXWindow_real_measure_le {B s Y : ℝ} (BPositive : 0 < B)
    (sPositive : 0 < s) (YOne : 1 ≤ Y) (radiusSmall : Y * s / B < 1) :
    volume.real (smallXWindow B s Y) ≤ 6 * Y ^ 2 * s / B := by
  let δ := Y * s / B
  let Q := Finset.Icc (1 : ℤ) ⌊Y⌋
  have YNonneg : 0 ≤ Y := zero_le_one.trans YOne
  have δNonneg : 0 ≤ δ := div_nonneg (mul_nonneg YNonneg sPositive.le) BPositive.le
  have cellCost (q : ℤ) (hq : q ∈ Q) :
      (∑ p ∈ Finset.Icc (-q) q, volume.real (rationalCell δ q p)) ≤ 6 * δ := by
    have qOne := (Finset.mem_Icc.mp hq).1
    have qPositive : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    calc
      _ = ((Finset.Icc (-q) q).card : ℝ) * (2 * δ / (q : ℝ)) := by
        simp only [rationalCell_real_measure δNonneg qOne, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * (q : ℝ)) * (2 * δ / (q : ℝ)) :=
        mul_le_mul_of_nonneg_right (numerator_card_le qOne)
          (div_nonneg (mul_nonneg zero_le_two δNonneg) qPositive.le)
      _ = _ := by
        field_simp [qPositive.ne']
        ring
  calc
    _ ≤ volume.real (⋃ q ∈ Q, ⋃ p ∈ Finset.Icc (-q) q, rationalCell δ q p) :=
      measureReal_mono (smallXWindow_subset_rationalCells BPositive sPositive YNonneg radiusSmall)
        (rationalCells_finite δ Q)
    _ ≤ ∑ q ∈ Q, volume.real (⋃ p ∈ Finset.Icc (-q) q, rationalCell δ q p) :=
      measureReal_biUnion_finset_le Q _
    _ ≤ ∑ q ∈ Q, ∑ p ∈ Finset.Icc (-q) q, volume.real (rationalCell δ q p) :=
      Finset.sum_le_sum (fun q _ => measureReal_biUnion_finset_le (Finset.Icc (-q) q) _)
    _ ≤ ∑ _q ∈ Q, 6 * δ := Finset.sum_le_sum cellCost
    _ = (Q.card : ℝ) * (6 * δ) := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Y * (6 * δ) := mul_le_mul_of_nonneg_right (denominator_card_le YOne)
      (mul_nonneg (by norm_num) δNonneg)
    _ = _ := by dsimp only [δ]; ring

/-- The window has finite measure independently of its rational cover. -/
theorem smallXWindow_ne_top (B s Y : ℝ) : volume (smallXWindow B s Y) ≠ ∞ := by
  have subset : smallXWindow B s Y ⊆ Icc leftEnd rightEnd := fun _ h => h.1
  have finite : volume (Icc leftEnd rightEnd) ≠ ∞ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  exact measure_ne_top_of_subset subset finite

/-- The same estimate for Lebesgue measure valued in the extended reals. -/
theorem smallXWindow_measure_le {B s Y : ℝ} (BPositive : 0 < B)
    (sPositive : 0 < s) (YOne : 1 ≤ Y) (radiusSmall : Y * s / B < 1) :
    volume (smallXWindow B s Y) ≤ ENNReal.ofReal (6 * Y ^ 2 * s / B) := by
  have bound := ENNReal.ofReal_le_ofReal (smallXWindow_real_measure_le BPositive sPositive YOne radiusSmall)
  change ENNReal.ofReal (volume (smallXWindow B s Y)).toReal ≤ _ at bound
  rwa [ENNReal.ofReal_toReal (smallXWindow_ne_top B s Y)] at bound

end
end KiwiLean.R189.WindingRationalWindows
