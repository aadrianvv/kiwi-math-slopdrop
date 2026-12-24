import KiwiLean.R193GridMeasure
import KiwiLean.R193ArbitraryModerate
import KiwiLean.R193PolarCovariance
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# R193 §3: final counting comparison and all-volume assembly

The large hard-product branch consumes the volume comparison along one
actual shortest-normal restriction chain. For its same terminal section,
apply (8) to the witnessed radius \(r=1/(4n)\). Then combine the large
branch with the already-proved easy-product and moderate-volume cases.
The geometric (9) chain remains an explicit input to this chapter.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Pointwise

noncomputable section

namespace KiwiLean.R193FinalSlicing

open R193UpperCollision (Space realGrid LatticeSpanned closedPolar)
open R193Minima (SpansWithLatticePoints initialMinimaProduct successiveMinimum
  polar_successiveMinimum_one_le successiveMinimum_le_successiveMinimum rankRadii_polar_nonempty)
open R193ProductEndpoint (standardVolumeScale standardVolumeScale_pos ReverseVolumeProductBound
  polar_estimates_of_reverse_volume_product)
open R193LargeVolumeGrid (standardLattice latticeIn RestrictionState small_cover_of_restriction_state
  first_minimum_gt_four_pow large_volume_hard_branch_small_endpoint_cover)
open R193GridMeasure (latticeIn_isZLattice ambient_count_between_scaled_volumes
  section_count_between_scaled_volumes standardLattice_covolume)
open R193EasyProduct (initial_product_le_scale_pow easy_product_lattice_slice
  moderate_volume_standard_lattice_slice)
open R193LatticeNormalization (LatticeSpannedIn normalizedBody normalized_body_conditions
  lattice_slice_of_normalized)
open R193ArbitraryModerate (latticeVolumeScale standardVolumeScale_normalizedBody)
open R193PolarCovariance (reverseVolumeProduct_normalized_iff)

variable {n : ℕ}

/-- The precise normalized-volume ledger from (9) along one restriction
chain. The covariance, final count conversion and constant are not
assumed in this predicate. -/
def RestrictionVolumeBound (K : Set (Space n)) (j : ℕ) : Prop :=
  ∃ H : Submodule ℝ (Space n), RestrictionState K j H ∧
    ∃ ν : Measure H, ν.IsAddHaarMeasure ∧
      (volume : Measure (Space n)).real K / ZLattice.covolume (standardLattice n) volume ≤
        (2 : ℝ)^j * initialMinimaProduct (closedPolar K) j *
          (ν.real (H.subtype ⁻¹' K) / ZLattice.covolume (latticeIn H) ν)

/-- This is used only in the genuinely large, hard-product case. -/
def HardVolumeChain (K : Set (Space n)) (j : ℕ) : Prop :=
  2*j < n →
  (16 : ℝ)^n < standardVolumeScale K →
  (1/2 : ℝ)^n * standardVolumeScale K^j < initialMinimaProduct (closedPolar K) j →
  RestrictionVolumeBound K j

private theorem small_radius_bounds (hn : 2 ≤ n) :
    0 ≤ 1 / (4 * (n : ℝ)) ∧ 1 / (4 * (n : ℝ)) ≤ 1 := by
  have nReal : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have denominator : 0 < 4 * (n : ℝ) := by linarith
  exact ⟨div_nonneg zero_le_one denominator.le, (div_le_one₀ denominator).mpr (by linarith)⟩

/-- The dilation loss from (8) at the two endpoints is at most two.
Bernoulli gives \((1-r)^n\ge3/4\); \((1+r)(1-r)\le1\) gives
\((1+r)^n\le4/3\), which is slightly stronger than needed. -/
theorem small_cover_dilation_factor (hn : 2 ≤ n) (j : ℕ) :
    (1 + 1 / (4 * (n : ℝ)))^n ≤ 2 * (1 - 1 / (4 * (n : ℝ)))^(n-j) := by
  let r := 1 / (4 * (n : ℝ))
  change (1 + r)^n ≤ 2 * (1-r)^(n-j)
  obtain ⟨rNonnegative, rSmall⟩ := small_radius_bounds hn
  change 0 ≤ r at rNonnegative
  change r ≤ 1 at rSmall
  have nPos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have nr : (n : ℝ) * r = 1/4 := by
    dsimp [r]
    field_simp [nPos.ne']
  have smaller : 0 ≤ 1-r := sub_nonneg.mpr rSmall
  have larger : 0 ≤ 1+r := add_nonneg zero_le_one rNonnegative
  have bernoulli := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ 1-r by linarith) n
  rw [show (1-r)-1 = -r by ring, mul_neg, nr] at bernoulli
  have lower : (3/4 : ℝ) ≤ (1-r)^n := by linarith only [bernoulli]
  have sectionLower : (3/4 : ℝ) ≤ (1-r)^(n-j) :=
    lower.trans (pow_le_pow_of_le_one smaller (by linarith) (Nat.sub_le ..))
  have baseProduct : (1+r) * (1-r) ≤ (1 : ℝ) := by nlinarith only [sq_nonneg r]
  have product : (1+r)^n * (1-r)^n ≤ 1 := calc
    _ = ((1+r) * (1-r))^n := (mul_pow _ _ _).symm
    _ ≤ (1 : ℝ)^n := pow_le_pow_left₀ (mul_nonneg larger smaller) baseProduct n
    _ = _ := one_pow _
  have upper : (1+r)^n * (3/4 : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left lower (pow_nonneg larger _)).trans product
  linarith only [upper, sectionLower]

private theorem power_loss_le_four_pow {j : ℕ} (positiveCodimension : 1 ≤ j) :
    2 * (2 : ℝ)^j ≤ (4 : ℝ)^j := by
  have twoLe : (2 : ℝ) ≤ 2^j := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) positiveCodimension)
  calc
    _ ≤ (2 : ℝ)^j * (2 : ℝ)^j := mul_le_mul_of_nonneg_right twoLe (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

/-- The exact real comparison of (145)–(151), taking the two count
inequalities from (8) and the same-section volume comparison from (9). -/
theorem count_le_four_scale_pow {n j : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j)
    {T P V W A B : ℝ} (tNonnegative : 0 ≤ T) (pNonnegative : 0 ≤ P)
    (wNonnegative : 0 ≤ W) (bNonnegative : 0 ≤ B)
    (prefixBound : P ≤ T^j) (volumeStep : V ≤ (2 : ℝ)^j * P * W)
    (ambient : A ≤ (1 + 1/(4*(n : ℝ)))^n * V)
    (sectionCount : (1 - 1/(4*(n : ℝ)))^(n-j) * W ≤ B) :
    A ≤ (4*T)^j * B := by
  let r : ℝ := 1 / (4 * (n : ℝ))
  let plus := (1+r)^n
  let minus := (1-r)^(n-j)
  change A ≤ plus * V at ambient
  change minus * W ≤ B at sectionCount
  have plusNonnegative : 0 ≤ plus := by
    dsimp [plus]
    exact pow_nonneg (add_nonneg zero_le_one (small_radius_bounds hn).1) _
  have coeffNonnegative : 0 ≤ (2 : ℝ)^j * P := mul_nonneg (by positivity) pNonnegative
  have dilation : plus ≤ 2*minus := small_cover_dilation_factor hn j
  have plusTimes : plus * W ≤ 2*B := calc
    _ ≤ (2*minus) * W := mul_le_mul_of_nonneg_right dilation wNonnegative
    _ = 2*(minus*W) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left sectionCount (by norm_num)
  have finalFactor : 2 * ((2 : ℝ)^j * T^j) ≤ (4*T)^j := calc
    _ = (2 * (2 : ℝ)^j) * T^j := (mul_assoc _ _ _).symm
    _ ≤ (4 : ℝ)^j * T^j := mul_le_mul_of_nonneg_right (power_loss_le_four_pow hj) (pow_nonneg tNonnegative _)
    _ = _ := (mul_pow _ _ _).symm
  calc
    A ≤ plus * V := ambient
    _ ≤ plus * ((2 : ℝ)^j * P * W) := mul_le_mul_of_nonneg_left volumeStep plusNonnegative
    _ = ((2 : ℝ)^j * P) * (plus * W) := by ring
    _ ≤ ((2 : ℝ)^j * P) * (2*B) := mul_le_mul_of_nonneg_left plusTimes coeffNonnegative
    _ ≤ ((2 : ℝ)^j * T^j) * (2*B) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left prefixBound (by positivity))
        (mul_nonneg (by norm_num) bNonnegative)
    _ = (2 * ((2 : ℝ)^j * T^j)) * B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right finalFactor bNonnegative

/-- The large hard-product branch of §3, consuming the volume comparison
from the actual same-section restriction chain. It returns the sharper
factor \((4T)^j\). -/
theorem large_hard_lattice_slice_of_volume_chain (K : Set (Space n)) (hn : 2 ≤ n)
    (compact : IsCompact K) (convex : Convex ℝ K) (origin : (0 : Space n) ∈ interior K)
    (symmetric : ∀ x ∈ K, -x ∈ K) (spanning : SpansWithLatticePoints K)
    (reverse : ReverseVolumeProductBound K) {j : ℕ} (positiveCodimension : 1 ≤ j)
    (smallCodimension : 2*j < n) (large : (16 : ℝ)^n < standardVolumeScale K)
    (hard : (1/2 : ℝ)^n * standardVolumeScale K^j < initialMinimaProduct (closedPolar K) j)
    (chain : RestrictionVolumeBound K j) :
    ∃ H : Submodule ℝ (Space n), LatticeSpanned H ∧ Module.finrank ℝ H = n-j ∧
      ((K ∩ Set.range (@realGrid n)).ncard : ℝ) ≤ (4 * standardVolumeScale K)^j *
        ((K ∩ (H : Set (Space n)) ∩ Set.range (@realGrid n)).ncard : ℝ) := by
  obtain ⟨H, state, ν, isHaar, volumeStep⟩ := chain
  rw [standardLattice_covolume, div_one] at volumeStep
  let _ : ν.IsAddHaarMeasure := isHaar
  let _ : IsZLattice ℝ (latticeIn H) := latticeIn_isZLattice H state.1
  have ambientCover :=
    (large_volume_hard_branch_small_endpoint_cover K hn compact convex origin symmetric spanning
      reverse positiveCodimension smallCodimension large hard).1
  have hFirst := first_minimum_gt_four_pow K hn compact origin symmetric spanning reverse
    positiveCodimension smallCodimension large hard
  have sectionCover := small_cover_of_restriction_state K hn compact convex symmetric origin
    (by omega : j < n) H state hFirst
  obtain ⟨nonnegative, small⟩ := small_radius_bounds hn
  have upper := (ambient_count_between_scaled_volumes K nonnegative small compact convex symmetric ambientCover).2
  have lower :=
    (section_count_between_scaled_volumes H state.1 ν K nonnegative small compact convex symmetric sectionCover).1
  rw [state.2.1] at lower
  have tPositive := standardVolumeScale_pos K (by omega) compact origin
  have total := (polar_estimates_of_reverse_volume_product K hn compact origin symmetric spanning reverse).1
  let a := successiveMinimum (closedPolar K)
  have positive : ∀ i < n, 0 < a i := fun _ hi =>
    zero_lt_one.trans_le (polar_successiveMinimum_one_le symmetric compact spanning hi)
  have ordered : ∀ i k, i ≤ k → k < n → a i ≤ a k := fun _ _ hle hk =>
    successiveMinimum_le_successiveMinimum _ hle (rankRadii_polar_nonempty symmetric compact hk)
  have prefixBound : initialMinimaProduct (closedPolar K) j ≤ standardVolumeScale K^j :=
    initial_product_le_scale_pow a (by omega) tPositive positive ordered total
  have prefixNonnegative : 0 ≤ initialMinimaProduct (closedPolar K) j :=
    Finset.prod_nonneg (fun i hi => (positive i (by have := Finset.mem_range.mp hi; omega)).le)
  have sectionNormalizedNonnegative : 0 ≤ ν.real (H.subtype ⁻¹' K) / ZLattice.covolume (latticeIn H) ν :=
    div_nonneg measureReal_nonneg (ZLattice.covolume_pos (latticeIn H) ν).le
  exact ⟨H, state.1, state.2.1, count_le_four_scale_pow hn positiveCodimension tPositive.le
    prefixNonnegative sectionNormalizedNonnegative (Nat.cast_nonneg _) prefixBound volumeStep upper lower⟩

private theorem increase_slicing_factor {n j : ℕ} {K : Set (Space n)} {u T : ℝ}
    (factors : u^j ≤ (6 * ((2 : ℝ)^16 * T))^j)
    (slice : ∃ H : Submodule ℝ (Space n), LatticeSpanned H ∧ Module.finrank ℝ H = n-j ∧
      ((K ∩ Set.range (@realGrid n)).ncard : ℝ) ≤ u^j *
        ((K ∩ (H : Set (Space n)) ∩ Set.range (@realGrid n)).ncard : ℝ)) :
    ∃ H : Submodule ℝ (Space n), LatticeSpanned H ∧ Module.finrank ℝ H = n-j ∧
      ((K ∩ Set.range (@realGrid n)).ncard : ℝ) ≤ (6 * ((2 : ℝ)^16 * T))^j *
        ((K ∩ (H : Set (Space n)) ∩ Set.range (@realGrid n)).ncard : ℝ) := by
  obtain ⟨H, spanned, dim, h⟩ := slice
  exact ⟨H, spanned, dim, h.trans (mul_le_mul_of_nonneg_right factors (Nat.cast_nonneg _))⟩

/-- All volume regimes and all the original codimensions in the standard
lattice. The large hard-product chain is needed only in that branch. -/
theorem standard_lattice_slice_of_volume_chain (K : Set (Space n)) (hn : 2 ≤ n)
    (compact : IsCompact K) (convex : Convex ℝ K) (origin : (0 : Space n) ∈ interior K)
    (symmetric : ∀ x ∈ K, -x ∈ K) (spanning : SpansWithLatticePoints K)
    (reverse : ReverseVolumeProductBound K) (j : ℕ) (positiveCodimension : 1 ≤ j) (proper : j < n)
    (chain : HardVolumeChain K j) :
    ∃ H : Submodule ℝ (Space n), LatticeSpanned H ∧ Module.finrank ℝ H = n-j ∧
      ((K ∩ Set.range (@realGrid n)).ncard : ℝ) ≤ (6 * ((2 : ℝ)^16 * standardVolumeScale K))^j *
        ((K ∩ (H : Set (Space n)) ∩ Set.range (@realGrid n)).ncard : ℝ) := by
  let T := standardVolumeScale K
  have tPositive : 0 < T := standardVolumeScale_pos K (by omega) compact origin
  have largeFactor : 6*T ≤ 6 * ((2 : ℝ)^16 * T) := by
    nlinarith only [tPositive.le, show (1 : ℝ) ≤ (2 : ℝ)^16 by norm_num]
  by_cases moderate : T ≤ (16 : ℝ)^n
  · exact moderate_volume_standard_lattice_slice K hn compact origin convex symmetric spanning
      moderate j positiveCodimension proper reverse
  · by_cases easy : n ≤ 2*j ∨ initialMinimaProduct (closedPolar K) j ≤ (1/2 : ℝ)^n * T^j
    · have total := (polar_estimates_of_reverse_volume_product K hn compact origin symmetric spanning reverse).1
      have slice := easy_product_lattice_slice K compact convex symmetric spanning j proper.le tPositive total easy
      exact increase_slicing_factor (pow_le_pow_left₀ (by positivity) largeFactor j) slice
    · have small : 2*j < n := lt_of_not_ge (fun contra => easy (Or.inl contra))
      have large : (16 : ℝ)^n < T := lt_of_not_ge moderate
      have hard : (1/2 : ℝ)^n * T^j < initialMinimaProduct (closedPolar K) j :=
        lt_of_not_ge (fun contra => easy (Or.inr contra))
      have slice := large_hard_lattice_slice_of_volume_chain K hn compact convex origin
        symmetric spanning reverse positiveCodimension small large hard (chain small large hard)
      have grow : 4*T ≤ 6 * ((2 : ℝ)^16 * T) := (by linarith [tPositive.le] : 4*T ≤ 6*T).trans largeFactor
      exact increase_slicing_factor (pow_le_pow_left₀ (by positivity) grow j) slice

/-- The upper bound of R193 in the original full-rank lattice. Only
the external reverse-volume theorem on \(K\) and the (9) chain in the
large hard-product normalized case remain explicit. The factor is
\( (6\cdot 2^{16} \, n\,v)^j\) in the manuscript. -/
theorem arbitrary_lattice_slice_of_volume_chain (L : Submodule ℤ (Space n))
    [DiscreteTopology L] [IsZLattice ℝ L]
    (K : Set (Space n)) (hn : 2 ≤ n) (compact : IsCompact K) (convex : Convex ℝ K)
    (origin : (0 : Space n) ∈ interior K) (symmetric : ∀ x ∈ K, -x ∈ K)
    (spanning : Submodule.span ℝ (K ∩ (L : Set (Space n))) = ⊤)
    (reverse : ReverseVolumeProductBound K)
    (j : ℕ) (positiveCodimension : 1 ≤ j) (proper : j < n)
    (chain : HardVolumeChain (normalizedBody L K) j) :
    ∃ H : Submodule ℝ (Space n), LatticeSpannedIn L H ∧ Module.finrank ℝ H = n-j ∧
      ((K ∩ (L : Set (Space n))).ncard : ℝ) ≤ (6 * ((2 : ℝ)^16 * latticeVolumeScale L K))^j *
        ((K ∩ (H : Set (Space n)) ∩ (L : Set (Space n))).ncard : ℝ) := by
  obtain ⟨compact', convex', origin', symmetric', spanning'⟩ :=
    normalized_body_conditions L K compact convex origin symmetric spanning
  have reverse' := (reverseVolumeProduct_normalized_iff L K).mpr reverse
  have standard := standard_lattice_slice_of_volume_chain (normalizedBody L K) hn compact' convex'
    origin' symmetric' spanning' reverse' j positiveCodimension proper chain
  rw [standardVolumeScale_normalizedBody L K] at standard
  exact lattice_slice_of_normalized L K j _ standard

#print axioms small_cover_dilation_factor
#print axioms count_le_four_scale_pow
#print axioms large_hard_lattice_slice_of_volume_chain
#print axioms standard_lattice_slice_of_volume_chain
#print axioms arbitrary_lattice_slice_of_volume_chain

end KiwiLean.R193FinalSlicing
