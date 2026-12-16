import Mathlib.Tactic.NormNum
import KiwiLean.R209.ConcreteBlockFibers
import KiwiLean.R209.BlockIntervalCharge
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

/-!
# R209 §5.2: the literal finite recursion step

Apply the projection to an actual parity-tagged template word. The
earlier word bounds provide only the two projected weak matching
estimates. The three local comparison cases are obtained from the
actual template blocks. This proves the first line of the displayed
recurrence (6), preserving the original slack constant six.
-/

set_option autoImplicit false

namespace KiwiLean.R209

/-- A length-normalized bound on every weak matching in every interval
of a given finite word, with a real density parameter. -/
def WeakMatchingDensityCap {α : Type*} (word : ℕ → α) (n : ℕ) (density : ℝ) : Prop :=
  ∀ {lo hi : ℕ}, hi ≤ n → ∀ pairs : List IndexPair,
    WeakIncreasingPairs pairs → MatchesIn word lo hi pairs →
      (pairs.length : ℝ) ≤ density * ((hi - lo : ℕ) : ℝ)

variable {p t N : ℕ} [Fact p.Prime]

/-- The actual first-line interval recurrence (6). Here the recursive
word has density `recDensity`, the adjacent auxiliary cap has scale
\(p^2\), and `scoreCap` is the table's actual distinct-index bound.
The final theorem concerns the original finite `taggedWord`. -/
theorem literal_taggedWord_interval_step {T : Type*} [DecidableEq T]
    (labels : Fin N → BlockLabel p t) (indices : Fin N → T) (table : T → SlotTemplate p (p / t))
    (blockPositive : 0 < p / t * p)
    (recDensity : ℝ) (recDensityNonneg : 0 ≤ recDensity)
    (recursiveCap : WeakMatchingDensityCap (observeFinite (blockLabelCode ∘ labels)) N recDensity)
    (auxiliaryCap : AdjacentMatchingCap (observeFinite indices) N 1 (p ^ 2))
    (scoreCap : ℕ) (tableBound : ∀ u v : T, u ≠ v → templateScore (table u) (table v) ≤ scoreCap)
    {lo hi : ℕ} (hiIn : hi ≤ N * (p / t * p)) {pairs : List IndexPair}
    (ordered : WeakIncreasingPairs pairs)
    (valid : MatchesIn (observeFinite (taggedWord labels (fun j => table (indices j)))) lo hi pairs) :
    (pairs.length : ℝ) ≤ (3 / ((p / t * p : ℕ) : ℝ)) *
      (4 + recDensity * scoreCap + 6 * ((p / t * p : ℕ) : ℝ) / (p : ℝ) ^ 2) *
      ((hi - lo : ℕ) : ℝ) := by
  let L := p / t * p
  let A := (hi - lo : ℕ)
  let B := blockMeetingWidth L lo hi
  let e := (hi - 1) / L + 1
  let templates : Fin N → SlotTemplate p (p / t) := fun j => table (indices j)
  let letters := literalNatBlockWord labels templates
  let labelWord := observeFinite (blockLabelCode ∘ labels)
  let indexWord := observeFinite indices
  let labelPairs := equalProjectedPairs labelWord (fun i => i / L) pairs
  let indexPairs := equalProjectedPairs indexWord (fun i => i / L) pairs
  let rate : ℝ := 4 + recDensity * scoreCap + 6 * (L : ℝ) / (p : ℝ) ^ 2
  change (pairs.length : ℝ) ≤ (3 / (L : ℝ)) * rate * (A : ℝ)
  have pPositive : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have lPositive : 0 < (L : ℝ) := by exact_mod_cast blockPositive
  have rateNonneg : 0 ≤ rate := by
    dsimp [rate]
    positivity [recDensityNonneg]
  by_cases empty : pairs = []
  · rw [empty, List.length_nil, Nat.cast_zero]
    positivity
  have actual := actualTaggedMatching_lifts labels templates hiIn valid
  obtain ⟨q, qIn⟩ : ∃ q, q ∈ pairs := by
    cases pairs with
    | nil => exact (empty rfl).elim
    | cons q rest => exact ⟨q, List.mem_cons_self ..⟩
  have hiPositive : 0 < hi := Nat.zero_lt_of_lt (valid q qIn).2.2.1
  have cellEnd : e ≤ N := by
    have before : hi - 1 < N * L := (Nat.sub_lt hiPositive (by decide)).trans_le hiIn
    exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul blockPositive).mpr before)
  obtain ⟨_, widthCost, labelWeak, labelValid, indexWeak, indexValid, charge⟩ :=
    tagged_weakMatching_block_charge blockPositive letters
      (literalNatBlockWord_uniqueWithin labels templates blockPositive) labelWord indexWord empty ordered actual
      2 scoreCap L
      (fun b hb strict => literal_blockFiber_bound labels indices table blockPositive scoreCap tableBound hiIn actual b hb strict)
  have labelCost : (labelPairs.length : ℝ) ≤ recDensity * (B : ℝ) :=
    recursiveCap cellEnd labelPairs labelWeak labelValid
  have indexCost4 : (indexPairs.length : ℝ) * (p : ℝ) ^ 2 ≤ 4 * (B : ℝ) := by
    exact_mod_cast weakMatching_bound_of_adjacentCap_sq auxiliaryCap cellEnd indexWeak indexValid
  have indexCost : (indexPairs.length : ℝ) ≤ 6 * (B : ℝ) / (p : ℝ) ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos pPositive)).mpr
    exact indexCost4.trans (mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ 6 by norm_num) (Nat.cast_nonneg B))
  have naturalCharge : pairs.length ≤ 2 * B * 2 + labelPairs.length * scoreCap + indexPairs.length * L := charge
  have actualCharge : (pairs.length : ℝ) ≤ (B : ℝ) * rate := by
    calc
      (pairs.length : ℝ) ≤ (B : ℝ) * 4 + (labelPairs.length : ℝ) * (scoreCap : ℝ) +
          (indexPairs.length : ℝ) * (L : ℝ) := by
        have h : (pairs.length : ℝ) ≤ (↑(2 * B * 2 + labelPairs.length * scoreCap + indexPairs.length * L) : ℝ) := by
          exact_mod_cast naturalCharge
        push_cast at h
        convert h using 1
        ring
      _ ≤ (B : ℝ) * 4 + (recDensity * (B : ℝ)) * (scoreCap : ℝ) +
          (6 * (B : ℝ) / (p : ℝ) ^ 2) * (L : ℝ) :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right labelCost (by positivity)))
          (mul_le_mul_of_nonneg_right indexCost lPositive.le)
      _ = _ := by dsimp [rate]; ring
  have widthBound : (B : ℝ) ≤ 3 * (A : ℝ) / (L : ℝ) := by
    apply (le_div_iff₀ lPositive).mpr
    exact_mod_cast widthCost
  calc
    (pairs.length : ℝ) ≤ (B : ℝ) * rate := actualCharge
    _ ≤ (3 * (A : ℝ) / (L : ℝ)) * rate := mul_le_mul_of_nonneg_right widthBound rateNonneg
    _ = _ := by ring

#print axioms literal_taggedWord_interval_step

end KiwiLean.R209
