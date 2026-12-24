module

public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecificLimits.Basic
public import KiwiLean.R189.WindingOutsideScales

@[expose] public section

/-!
# R189: the assembled outside contribution in §2.3

Use the actual measurable minimum X to partition the small-X outside
region. The first band is [√2,2); the rest are [2^n,2^(n+1)).
Each piece sits in the checked coprime-witness band. A finite level
partition and a geometric series give a numerical exponential
bound. Adding the independently bounded large-X region gives the
entire normalized outside integral. The central interval and final
contraction are deliberately separate.
-/

namespace KiwiLean.R189.WindingOutsideIntegral

open Set MeasureTheory Module
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.WindingMassComparison KiwiLean.R189.WindingMinimumScale
open KiwiLean.R189.WindingBandIntegral KiwiLean.R189.WindingOutsideScales
open KiwiLean.R189.IntermediateScaleGaussian

noncomputable section

local notation "leftEdge" => (-(1 / 2) : ℝ)
local notation "rightEdge" => (1 / 2 : ℝ)

/-- Index of the half-open dyadic band, keeping [√2,2) as band zero. -/
def bandIndex (x : ℝ) : ℕ :=
  if x < 2 then 0 else ⌊Real.log x / Real.log 2⌋₊

def lowerGridIndex (n : ℕ) : ℕ := if n = 0 then 1 else 2 * n

def bandLower (n : ℕ) : ℝ := (2 : ℝ) ^ ((lowerGridIndex n : ℝ) / 2)

def bandUpper (n : ℕ) : ℝ := (2 : ℝ) ^ (n + 1)

theorem measurable_bandIndex : Measurable bandIndex := by
  unfold bandIndex
  exact Measurable.ite measurableSet_Iio measurable_const (Real.measurable_log.div_const _).nat_floor

theorem bandLower_zero : bandLower 0 = Real.sqrt 2 := by
  simp [bandLower, lowerGridIndex, Real.sqrt_eq_rpow]

theorem bandLower_of_ne_zero {n : ℕ} (nonzero : n ≠ 0) : bandLower n = (2 : ℝ) ^ n := by
  rw [bandLower, lowerGridIndex, ite_eq_right nonzero, Nat.cast_mul, Nat.cast_ofNat,
    show (2 : ℝ) * (n : ℝ) / 2 = (n : ℝ) by ring, Real.rpow_natCast]

theorem lowerGridIndex_ge (n : ℕ) : n ≤ lowerGridIndex n := by
  by_cases h : n = 0
  · simp [h, lowerGridIndex]
  · rw [lowerGridIndex, ite_eq_right h]
    omega

private theorem peel_scaleCount_pos {h : ℕ} {σ B s : ℝ} (P : PeelScales h σ B s) :
    1 ≤ scaleCount σ := by
  have reciprocalTwo : (2 : ℝ) ≤ 1 / σ := (le_div_iff₀ P.sigmaPositive).mpr
    (by linarith only [P.sigma_half])
  have logTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have logLe := Real.log_le_log (by norm_num : (0 : ℝ) < 2) reciprocalTwo
  have ellOne : 1 ≤ Real.log (1 / σ) / Real.log 2 :=
    (le_div_iff₀ logTwoPos).mpr (by simpa only [one_mul] using logLe)
  have ceilLe : 4 * (Real.log (1 / σ) / Real.log 2) ≤ (scaleCount σ : ℝ) := Nat.le_ceil _
  exact_mod_cast (show (1 : ℝ) ≤ (scaleCount σ : ℝ) by linarith only [ellOne, ceilLe])

/-- Every small-X outside point has an index with the literal dyadic
range, a permissible upper endpoint, and a usable (6) grid index. -/
theorem bandIndex_data {h : ℕ} {σ B s x : ℝ} (P : PeelScales h σ B s)
    (xLower : Real.sqrt 2 ≤ x) (xUpper : x < 1 / σ ^ 2) :
    let n := bandIndex x
    bandLower n ≤ x ∧ x ≤ bandUpper n ∧ bandUpper n ≤ 2 / σ ^ 2 ∧
      lowerGridIndex n ≤ scaleCount σ := by
  intro n
  by_cases first : x < 2
  · have nZero : n = 0 := by
      change (if x < 2 then 0 else ⌊Real.log x / Real.log 2⌋₊) = 0
      exact ite_eq_left first
    have upperBasic : (2 : ℝ) ≤ 2 / σ ^ 2 := by
      apply (le_div_iff₀ (pow_pos P.sigmaPositive 2)).mpr
      have square := pow_le_pow_left₀ P.sigmaPositive.le P.sigma_half 2
      linarith only [square]
    rw [nZero, bandLower_zero]
    change Real.sqrt 2 ≤ x ∧ x ≤ (2 : ℝ) ^ (0 + 1 : ℕ) ∧
      (2 : ℝ) ^ (0 + 1 : ℕ) ≤ 2 / σ ^ 2 ∧ lowerGridIndex 0 ≤ scaleCount σ
    exact ⟨xLower, by simpa only [zero_add, pow_one] using first.le,
      by simpa only [zero_add, pow_one] using upperBasic,
      by simpa [lowerGridIndex] using peel_scaleCount_pos P⟩
  · let t := Real.log x / Real.log 2
    have nDef : n = ⌊t⌋₊ := by
      change (if x < 2 then 0 else ⌊Real.log x / Real.log 2⌋₊) = _
      exact ite_eq_right first
    have xTwo : 2 ≤ x := le_of_not_gt first
    have xPositive : 0 < x := zero_lt_two.trans_le xTwo
    have logTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have tOne : 1 ≤ t := (le_div_iff₀ logTwoPos).mpr
      (by simpa only [one_mul] using Real.log_le_log (by norm_num : (0 : ℝ) < 2) xTwo)
    have tNonneg : 0 ≤ t := zero_le_one.trans tOne
    have nOne : 1 ≤ n := by
      rw [nDef]
      exact (Nat.le_floor_iff tNonneg).mpr (by simpa only [Nat.cast_one] using tOne)
    have nNonzero : n ≠ 0 := by omega
    have nLe : (n : ℝ) ≤ t := by rw [nDef]; exact Nat.floor_le tNonneg
    have nSucc : t < (n : ℝ) + 1 := by rw [nDef]; exact Nat.lt_floor_add_one t
    have tTimes : t * Real.log 2 = Real.log x := div_mul_cancel₀ _ logTwoPos.ne'
    have lower : (2 : ℝ) ^ n ≤ x := by
      apply (Real.log_le_log_iff (pow_pos (by norm_num) n) xPositive).mp
      rw [Real.log_pow, ← tTimes]
      exact mul_le_mul_of_nonneg_right nLe logTwoPos.le
    have upper : x ≤ (2 : ℝ) ^ (n + 1) := by
      apply (Real.log_le_log_iff xPositive (pow_pos (by norm_num) _)).mp
      rw [Real.log_pow, Nat.cast_succ, ← tTimes]
      exact mul_le_mul_of_nonneg_right nSucc.le logTwoPos.le
    have endpointUpper : bandUpper n ≤ 2 / σ ^ 2 := by
      calc
        _ = 2 * (2 : ℝ) ^ n := by rw [bandUpper, pow_succ, mul_comm]
        _ ≤ 2 * x := mul_le_mul_of_nonneg_left lower zero_le_two
        _ ≤ _ := by
          rw [← mul_one_div]
          exact mul_le_mul_of_nonneg_left xUpper.le zero_le_two
    have logXLe : Real.log x ≤ 2 * Real.log (1 / σ) := by
      calc
        _ ≤ Real.log (1 / σ ^ 2) := Real.log_le_log xPositive xUpper.le
        _ = _ := by rw [one_div, Real.log_inv, Real.log_pow, one_div, Real.log_inv]; ring
    have tLe : t ≤ 2 * (Real.log (1 / σ) / Real.log 2) := by
      change Real.log x / Real.log 2 ≤ _
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right logXLe logTwoPos.le
    have countLower :
        4 * (Real.log (1 / σ) / Real.log 2) ≤ (scaleCount σ : ℝ) := Nat.le_ceil _
    have indexLeReal : 2 * (n : ℝ) ≤ (scaleCount σ : ℝ) :=
      by linarith only [nLe, tLe, countLower]
    have indexLe : lowerGridIndex n ≤ scaleCount σ := by
      rw [lowerGridIndex, ite_eq_right nNonzero]
      exact_mod_cast indexLeReal
    exact ⟨by rw [bandLower_of_ne_zero nNonzero]; exact lower, upper, endpointUpper, indexLe⟩

/-- Finite grid indices with exactly the hypotheses needed for the
band estimate. -/
def activeLevels (σ : ℝ) : Finset ℕ :=
  (Finset.range (scaleCount σ + 1)).filter fun n =>
    bandUpper n ≤ 2 / σ ^ 2 ∧ lowerGridIndex n ≤ scaleCount σ

/-- The actual minimum selects exactly one of the small outside pieces. -/
def smallLevel (B s σ : ℝ) (n : ℕ) : Set ℝ :=
  smallOutsideWindow B s σ ∩ (fun τ => bandIndex (minimumX B s τ)) ⁻¹' {n}

theorem measurable_smallLevel {B s σ : ℝ} (BPositive : 0 < B) (sPositive : 0 < s) (n : ℕ) :
    MeasurableSet (smallLevel B s σ n) :=
  (measurable_smallOutsideWindow BPositive sPositive).inter
    ((measurable_bandIndex.comp (measurable_minimumX BPositive sPositive)) (measurableSet_singleton n))

theorem smallLevel_disjoint (B s σ : ℝ) {n m : ℕ} (hne : n ≠ m) :
    Disjoint (smallLevel B s σ n) (smallLevel B s σ m) := by
  refine Set.disjoint_left.mpr fun τ hn hm => hne ?_
  have eqn : bandIndex (minimumX B s τ) = n := hn.2
  have eqm : bandIndex (minimumX B s τ) = m := hm.2
  exact eqn.symm.trans eqm

theorem smallOutside_eq_level_union {h : ℕ} {σ B s : ℝ} (P : PeelScales h σ B s) :
    smallOutsideWindow B s σ = ⋃ n ∈ activeLevels σ, smallLevel B s σ n := by
  ext τ
  constructor
  · intro outside
    let n := bandIndex (minimumX B s τ)
    have lower := (minimumX_bounds_off_central P.B_positive P.s_positive outside.1.2
      (abs_le.mpr outside.1.1)).1
    obtain ⟨_, _, limit, grid⟩ := bandIndex_data P lower outside.2
    have nLe : n ≤ scaleCount σ := (lowerGridIndex_ge n).trans grid
    have nIn : n ∈ activeLevels σ := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le nLe), limit, grid⟩
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨nIn, outside, rfl⟩⟩
  · intro inside
    obtain ⟨n, hn⟩ := mem_iUnion.mp inside
    exact ((mem_iUnion.mp hn).2).1

theorem smallLevel_subset_coprimeBand {h : ℕ} {σ B s : ℝ} (P : PeelScales h σ B s) (n : ℕ) :
    smallLevel B s σ n ⊆ coprimeBandWindow B s (bandLower n) (bandUpper n) := by
  intro τ hτ
  have lowest := (minimumX_bounds_off_central P.B_positive P.s_positive hτ.1.1.2
    (abs_le.mpr hτ.1.1.1)).1
  obtain ⟨low, high, _, _⟩ := bandIndex_data P lowest hτ.1.2
  have indexEq : bandIndex (minimumX B s τ) = n := hτ.2
  rw [indexEq] at low high
  obtain ⟨q, p, primitive, exactScale⟩ := minimumX_attained_primitive P.B_positive P.s_positive τ
  exact ⟨hτ.1.1.1, q, p, primitive, low.trans_eq exactScale.symm, exactScale.trans_le high⟩

/-- A common explicit decay rate for both the base and higher bands. -/
def outsideDecay (h : ℕ) : ℝ := (2 : ℝ) ^ (-(h : ℝ) / 5)

def bandCost (u : ℝ) (n : ℕ) : ℝ := if n = 0 then u else u ^ n

theorem outsideDecay_nonneg (h : ℕ) : 0 ≤ outsideDecay h := Real.rpow_nonneg (by norm_num) _

theorem outsideDecay_le_half {h : ℕ} (rankLarge : 8192 ≤ h) : outsideDecay h ≤ 1 / 2 := by
  have castLarge : (8192 : ℝ) ≤ (h : ℝ) := by exact_mod_cast rankLarge
  calc
    _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [castLarge])
    _ = _ := by rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_one]; norm_num

theorem dyadic_band_coefficient_le {h : ℕ} (rankLarge : 8192 ≤ h) (n : ℕ) :
    240 * bandUpper n ^ 2 * bandLower n ^ (-(49 / 100 : ℝ) * (h : ℝ)) ≤
      960 * bandCost (outsideDecay h) n := by
  have castLarge : (8192 : ℝ) ≤ (h : ℝ) := by exact_mod_cast rankLarge
  by_cases zero : n = 0
  · subst n
    rw [bandLower_zero, Real.sqrt_eq_rpow]
    have exponentOrder : -(49 / 200 : ℝ) * (h : ℝ) ≤ -(h : ℝ) / 5 := by
      linarith only [castLarge]
    calc
      _ = 960 * (2 : ℝ) ^ (-(49 / 200 : ℝ) * (h : ℝ)) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have exponent : (1 / 2 : ℝ) * (-(49 / 100 : ℝ) * (h : ℝ)) =
            -(49 / 200 : ℝ) * (h : ℝ) := by ring
        rw [exponent]
        norm_num [bandUpper]
      _ ≤ _ := by
        rw [bandCost, ite_eq_left rfl]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) exponentOrder)
          (by norm_num)
  · have upperEq : bandUpper n = 2 * (2 : ℝ) ^ n := by rw [bandUpper, pow_succ, mul_comm]
    have combinedPower :
        ((2 : ℝ) ^ n) ^ 2 * ((2 : ℝ) ^ n) ^ (-(49 / 100 : ℝ) * (h : ℝ)) =
          (2 : ℝ) ^ ((2 - (49 / 100 : ℝ) * (h : ℝ)) * (n : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_two,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    have exponentOrder :
        (2 - (49 / 100 : ℝ) * (h : ℝ)) * (n : ℝ) ≤ (-(h : ℝ) / 5) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [castLarge]) (Nat.cast_nonneg _)
    calc
      _ = 960 * (((2 : ℝ) ^ n) ^ 2 * ((2 : ℝ) ^ n) ^ (-(49 / 100 : ℝ) * (h : ℝ))) := by
        rw [upperEq, bandLower_of_ne_zero zero]
        ring
      _ = 960 * (2 : ℝ) ^ ((2 - (49 / 100 : ℝ) * (h : ℝ)) * (n : ℝ)) := by rw [combinedPower]
      _ ≤ 960 * (2 : ℝ) ^ ((-(h : ℝ) / 5) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) exponentOrder)
          (by norm_num)
      _ = _ := by
        rw [bandCost, ite_eq_right zero, outsideDecay, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]

/-- The zeroth cost is u, and the remaining costs form the geometric
tail beginning at u. Their total is at most 3u for 0≤u≤1/2. -/
theorem bandCost_finset_sum_le {u : ℝ} (uNonneg : 0 ≤ u) (uHalf : u ≤ 1 / 2)
    (S : Finset ℕ) : (∑ n ∈ S, bandCost u n) ≤ 3 * u := by
  have uLt : u < 1 := uHalf.trans_lt (by norm_num)
  have geometric : Summable fun n : ℕ => u ^ n :=
    summable_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg uNonneg])
  have nonnegative (n : ℕ) : 0 ≤ bandCost u n := by
    by_cases zero : n = 0
    · simpa only [bandCost, ite_eq_left zero] using uNonneg
    · simpa only [bandCost, ite_eq_right zero] using pow_nonneg uNonneg n
  have costSum : Summable (bandCost u) := geometric.of_nonneg_of_le nonnegative (fun n => by
    by_cases zero : n = 0
    · subst n
      rw [bandCost, ite_eq_left rfl, pow_zero]
      exact uLt.le
    · rw [bandCost, ite_eq_right zero])
  let tail := ∑' n : ℕ, if n = 0 then (0 : ℝ) else u ^ n
  have geometricSplit : (1 - u)⁻¹ = 1 + tail := by
    have h := geometric.tsum_eq_add_tsum_ite 0
    rw [tsum_geometric_of_lt_one uNonneg uLt, pow_zero] at h
    exact h
  have tailEq : tail = u / (1 - u) := by
    have inverseEq : (1 - u)⁻¹ = 1 + u / (1 - u) := by
      field_simp [sub_pos.mpr uLt |>.ne']
      ring
    linarith only [geometricSplit, inverseEq]
  have costSplit : (∑' n, bandCost u n) = u + tail := by
    have removeZero (n : ℕ) :
        (if n = 0 then 0 else bandCost u n) = if n = 0 then 0 else u ^ n := by
      by_cases h : n = 0 <;> simp [bandCost, h]
    have atZero : bandCost u 0 = u := by simp [bandCost]
    have offZero : (∑' n : ℕ, if n = 0 then 0 else bandCost u n) = tail :=
      tsum_congr removeZero
    calc
      _ = bandCost u 0 + (∑' n : ℕ, if n = 0 then 0 else bandCost u n) :=
        costSum.tsum_eq_add_tsum_ite 0
      _ = _ := by rw [atZero, offZero]
  have tailBound : tail ≤ 2 * u := by
    rw [tailEq]
    calc
      _ ≤ u / (1 / 2 : ℝ) :=
        div_le_div_of_nonneg_left uNonneg (by norm_num) (by linarith only [uHalf])
      _ = _ := by ring
  calc
    _ ≤ ∑' n, bandCost u n := costSum.sum_le_tsum S (fun n _ => nonnegative n)
    _ = u + tail := costSplit
    _ ≤ _ := by linarith only [tailBound]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

/-- The full small-X outside integral. Disjoint actual minimum bands
are used for the finite integral sum, each bounded by its checked
coprime-witness superset. -/
theorem integral_winding_ratio_smallOutside_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    {σ B s : ℝ} (P : PeelScales (Module.finrank ℝ E) σ B s)
    (covolumeLower : (1 / 10 : ℝ) ≤ ZLattice.covolume L)
    (initialMass : theta L σ 0 ≤ 2) (dualMass : theta (integralDual L) σ 0 ≤ 2) :
    (∫ τ in smallOutsideWindow B s σ, windingJointMass L B s τ / theta L B 0) ≤
      2880 * (s / B) * outsideDecay (Module.finrank ℝ E) := by
  let h := Module.finrank ℝ E
  let u := outsideDecay h
  let f (τ : ℝ) := windingJointMass L B s τ / theta L B 0
  have intUnit := winding_ratio_integrable_unit L P.B_positive P.s_positive
  have fNonnegative (τ : ℝ) : 0 ≤ f τ :=
    div_nonneg (tsum_nonneg fun _ => Real.exp_nonneg _)
      (zero_le_one.trans (one_le_theta L P.B_positive))
  have part (n : ℕ) (hn : n ∈ activeLevels σ) :
      (∫ τ in smallLevel B s σ n, f τ) ≤ (960 * (s / B)) * bandCost u n := by
    let A := bandLower n
    let Y := bandUpper n
    have constraints := (Finset.mem_filter.mp hn).2
    have YOne : 1 ≤ Y := one_le_pow₀ (by norm_num)
    have intoBand := smallLevel_subset_coprimeBand P n
    have bandIntoUnit : coprimeBandWindow B s A Y ⊆ Icc leftEdge rightEdge := fun _ hτ => hτ.1
    have enlarge : (∫ τ in smallLevel B s σ n, f τ) ≤ ∫ τ in coprimeBandWindow B s A Y, f τ :=
      setIntegral_mono_set (intUnit.mono_set bandIntoUnit) (ae_of_all _ fNonnegative)
        (ae_of_all _ (fun _ hτ => intoBand hτ))
    have bandBound := integral_winding_ratio_dyadic_band_le L P.B_positive P.s_positive P.sigmaPositive
      P.s_le_sigma P.rankLarge P.sigmaRank covolumeLower initialMass dualMass YOne
      (P.band_radius_lt_one constraints.1) (P.band_dual_width_le constraints.1) constraints.2
    calc
      _ ≤ ∫ τ in coprimeBandWindow B s A Y, f τ := enlarge
      _ ≤ 240 * Y ^ 2 * s / B * A ^ (-(49 / 100 : ℝ) * (h : ℝ)) := bandBound
      _ = (s / B) * (240 * Y ^ 2 * A ^ (-(49 / 100 : ℝ) * (h : ℝ))) := by ring
      _ ≤ (s / B) * (960 * bandCost u n) := mul_le_mul_of_nonneg_left
        (dyadic_band_coefficient_le P.rankLarge n)
        (div_nonneg P.s_positive.le P.B_positive.le)
      _ = _ := by ring
  have integralPieces :
      (∫ τ in smallOutsideWindow B s σ, f τ) = ∑ n ∈ activeLevels σ, ∫ τ in smallLevel B s σ n, f τ := by
    rw [smallOutside_eq_level_union P]
    apply integral_biUnion_finset
    · intro n _
      exact measurable_smallLevel P.B_positive P.s_positive n
    · intro n _ m _ hne
      exact smallLevel_disjoint B s σ hne
    · intro n _
      exact intUnit.mono_set (fun _ hτ => hτ.1.1.1)
  calc
    _ = ∑ n ∈ activeLevels σ, ∫ τ in smallLevel B s σ n, f τ := integralPieces
    _ ≤ ∑ n ∈ activeLevels σ, (960 * (s / B)) * bandCost u n := Finset.sum_le_sum part
    _ = (960 * (s / B)) * ∑ n ∈ activeLevels σ, bandCost u n := by rw [Finset.mul_sum]
    _ ≤ (960 * (s / B)) * (3 * u) :=
      mul_le_mul_of_nonneg_left
        (bandCost_finset_sum_le (outsideDecay_nonneg h) (outsideDecay_le_half P.rankLarge) (activeLevels σ))
        (mul_nonneg (by norm_num) (div_nonneg P.s_positive.le P.B_positive.le))
    _ = _ := by ring

/-- The complete normalized outside integral in §2.3, with an explicit
finite bound. The central region and final contraction are separate. -/
theorem integral_winding_ratio_outside_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    {σ B s : ℝ} (P : PeelScales (Module.finrank ℝ E) σ B s)
    (covolumeLower : (1 / 10 : ℝ) ≤ ZLattice.covolume L)
    (initialMass : theta L σ 0 ≤ 2) (dualMass : theta (integralDual L) σ 0 ≤ 2) :
    (∫ τ in outsideWindow B s, windingJointMass L B s τ / theta L B 0) ≤
      40 * σ ^ Module.finrank ℝ E + 2880 * (s / B) * outsideDecay (Module.finrank ℝ E) := by
  have intUnit := winding_ratio_integrable_unit L P.B_positive P.s_positive
  have largeInt := intUnit.mono_set
    (show largeOutsideWindow B s σ ⊆ Icc leftEdge rightEdge from fun _ h => h.1.1)
  have smallInt := intUnit.mono_set
    (show smallOutsideWindow B s σ ⊆ Icc leftEdge rightEdge from fun _ h => h.1.1)
  rw [outside_eq_large_union_small B s σ, setIntegral_union (large_small_outside_disjoint B s σ)
    (measurable_smallOutsideWindow P.B_positive P.s_positive) largeInt smallInt]
  exact add_le_add (integral_winding_ratio_largeOutside_le L P covolumeLower dualMass)
    (integral_winding_ratio_smallOutside_le L P covolumeLower initialMass dualMass)

end
end KiwiLean.R189.WindingOutsideIntegral
