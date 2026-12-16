import KiwiLean.R209.WeakMatching
import Mathlib.Data.List.Dedup
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# R209: the projection and charge of a weak matching in a block word

A weak list projects monotonically to ordered block pairs. Suppressing
duplicates preserves the order. The fiber over a block pair is strict
when letters are unique within each block. These facts justify charging
a comparison cap once per projected pair, and a second cap to the
exceptions, without assuming independence between the labels.
-/

set_option autoImplicit false

open scoped BigOperators

namespace KiwiLean.R209

/-- The ordered pair of block positions of a matched pair. -/
def blockPair (blockOf : ℕ → ℕ) (p : IndexPair) : IndexPair :=
  (blockOf p.1, blockOf p.2)

/-- The projected list with one occurrence of each ordered block pair. -/
def compressedBlockPairs (blockOf : ℕ → ℕ) (pairs : List IndexPair) : List IndexPair :=
  (pairs.map (blockPair blockOf)).dedup

@[simp] theorem mem_compressedBlockPairs {blockOf : ℕ → ℕ} {pairs : List IndexPair} {q : IndexPair} :
    q ∈ compressedBlockPairs blockOf pairs ↔ ∃ p ∈ pairs, blockPair blockOf p = q := by
  simp [compressedBlockPairs]

/-- Every distinct block pair occurs in monotone order even when one
block coordinate is revisited in subsequent pairs. -/
theorem compressedBlockPairs_weak {blockOf : ℕ → ℕ} (mono : Monotone blockOf)
    {pairs : List IndexPair} (ordered : WeakIncreasingPairs pairs) :
    WeakIncreasingPairs (compressedBlockPairs blockOf pairs) := by
  have monotoneImage : (pairs.map (blockPair blockOf)).Pairwise
      (fun p q => p.1 ≤ q.1 ∧ p.2 ≤ q.2) :=
    List.pairwise_map.mpr (ordered.imp (fun h => ⟨mono h.1, mono h.2.1⟩))
  have merged : (compressedBlockPairs blockOf pairs).Pairwise
      (fun p q => (p.1 ≤ q.1 ∧ p.2 ≤ q.2) ∧ p ≠ q) :=
    List.pairwise_and_iff.mpr ⟨monotoneImage.sublist (List.dedup_sublist _), List.nodup_dedup _⟩
  exact merged.imp (fun h => ⟨h.1.1, h.1.2, h.2⟩)

/-- A monotone run cannot leave and then return to the same block pair. -/
theorem blockPair_between_equal {blockOf : ℕ → ℕ} (mono : Monotone blockOf)
    {p q r : IndexPair} (hpq : p.1 ≤ q.1 ∧ p.2 ≤ q.2) (hqr : q.1 ≤ r.1 ∧ q.2 ≤ r.2)
    (same : blockPair blockOf p = blockPair blockOf r) :
    blockPair blockOf q = blockPair blockOf p := by
  apply Prod.ext
  · have endSame := congrArg Prod.fst same
    change blockOf p.1 = blockOf r.1 at endSame
    exact le_antisymm ((mono hqr.1).trans_eq endSame.symm) (mono hpq.1)
  · have endSame := congrArg Prod.snd same
    change blockOf p.2 = blockOf r.2 at endSame
    exact le_antisymm ((mono hqr.2).trans_eq endSame.symm) (mono hpq.2)

/-- The original pairs assigned to one projected block pair. The list
retains its original order, and all its multiplicities. -/
def blockPairFiber (blockOf : ℕ → ℕ) (q : IndexPair) (pairs : List IndexPair) : List IndexPair :=
  pairs.filter fun p => blockPair blockOf p == q

@[simp] theorem mem_blockPairFiber {blockOf : ℕ → ℕ} {q p : IndexPair} {pairs : List IndexPair} :
    p ∈ blockPairFiber blockOf q pairs ↔ p ∈ pairs ∧ blockPair blockOf p = q := by
  simp [blockPairFiber]

/-- If letters are distinct within each block, neither coordinate can
repeat in the fiber of an ordered block pair. No assumption of block
disjointness or distinctness between the two whole words is used. -/
theorem blockPairFiber_strict {α : Type*} {word : ℕ → α} {blockOf : ℕ → ℕ}
    (uniqueWithin : ∀ {i j : ℕ}, blockOf i = blockOf j → word i = word j → i = j)
    {lo hi : ℕ} {pairs : List IndexPair} (ordered : WeakIncreasingPairs pairs)
    (valid : MatchesIn word lo hi pairs) (q : IndexPair) :
    StrictIncreasingPairs (blockPairFiber blockOf q pairs) := by
  have filtered : (blockPairFiber blockOf q pairs).Pairwise
      (fun p p' => p.1 ≤ p'.1 ∧ p.2 ≤ p'.2 ∧ p ≠ p') := ordered.filter _
  have bothMembers := List.Pairwise.and_mem.mp filtered
  apply bothMembers.imp
  intro p p' h
  obtain ⟨hp0, hp⟩ := mem_blockPairFiber.mp h.1
  obtain ⟨hp'0, hp'⟩ := mem_blockPairFiber.mp h.2.1
  obtain ⟨leFirst, leSecond, different⟩ := h.2.2
  obtain ⟨_, _, _, _, _, eqP⟩ := valid p hp0
  obtain ⟨_, _, _, _, _, eqP'⟩ := valid p' hp'0
  have sameBlocks := hp.trans hp'.symm
  have sameFirst : blockOf p.1 = blockOf p'.1 := congrArg Prod.fst sameBlocks
  have sameSecond : blockOf p.2 = blockOf p'.2 := congrArg Prod.snd sameBlocks
  constructor
  · apply lt_of_le_of_ne leFirst
    intro firstSame
    have sameLetters := eqP.symm.trans ((congrArg word firstSame).trans eqP')
    exact different (Prod.ext firstSame (uniqueWithin sameSecond sameLetters))
  · apply lt_of_le_of_ne leSecond
    intro secondSame
    have sameLetters := eqP.trans ((congrArg word secondSame).trans eqP'.symm)
    exact different (Prod.ext (uniqueWithin sameFirst sameLetters) secondSame)

/-- Filter the projected list by matching labels (or by equal table
indices, using the very same operation with a different label function). -/
def equalProjectedPairs {β : Type*} [DecidableEq β] (labels : ℕ → β) (blockOf : ℕ → ℕ)
    (pairs : List IndexPair) : List IndexPair :=
  (compressedBlockPairs blockOf pairs).filter fun p => decide (labels p.1 = labels p.2)

/-- The equal-label or equal-index sublist is itself an actual weak
matching of the relevant block word, with the original endpoints. -/
theorem equalProjectedPairs_weakMatching {β : Type*} [DecidableEq β]
    (labels : ℕ → β) {blockOf : ℕ → ℕ} (mono : Monotone blockOf) {pairs : List IndexPair}
    (ordered : WeakIncreasingPairs pairs) {lo hi : ℕ}
    (inside : ∀ p ∈ pairs, lo ≤ blockOf p.1 ∧ lo ≤ blockOf p.2 ∧ blockOf p.1 < hi ∧ blockOf p.2 < hi)
    (differentBlocks : ∀ p ∈ pairs, blockOf p.1 ≠ blockOf p.2) :
    WeakIncreasingPairs (equalProjectedPairs labels blockOf pairs) ∧
      MatchesIn labels lo hi (equalProjectedPairs labels blockOf pairs) := by
  refine ⟨(compressedBlockPairs_weak mono ordered).filter _, ?_⟩
  intro q hq
  have data : q ∈ compressedBlockPairs blockOf pairs ∧ labels q.1 = labels q.2 := by
    simpa [equalProjectedPairs] using List.mem_filter.mp hq
  obtain ⟨p, hp, rfl⟩ := mem_compressedBlockPairs.mp data.1
  obtain ⟨firstLow, secondLow, firstHigh, secondHigh⟩ := inside p hp
  exact ⟨firstLow, secondLow, firstHigh, secondHigh, differentBlocks p hp, data.2⟩

private theorem strict_nat_list_length (xs : List ℕ) {lo hi : ℕ} (strict : xs.Pairwise (· < ·))
    (bounds : ∀ u ∈ xs, lo ≤ u ∧ u < hi) :
    xs.length ≤ hi - lo := by
  induction xs generalizing lo with
  | nil => exact Nat.zero_le _
  | cons p rest ih =>
    obtain ⟨toAll, tail⟩ := List.pairwise_cons.mp strict
    have head := bounds p (List.mem_cons_self ..)
    have restBound := ih (lo := p + 1) tail (fun q h =>
      ⟨toAll q h, (bounds q (List.mem_cons_of_mem _ h)).2⟩)
    simp only [List.length_cons]
    omega

/-- The base graph-free monotone pair cap: fewer than twice the
interval length in every nonempty interval. -/
theorem weakIncreasingPairs_length_lt_twice {pairs : List IndexPair} (ordered : WeakIncreasingPairs pairs)
    {lo hi : ℕ} (loLtHi : lo < hi)
    (inside : ∀ p ∈ pairs, lo ≤ p.1 ∧ lo ≤ p.2 ∧ p.1 < hi ∧ p.2 < hi) :
    pairs.length < 2 * (hi - lo) := by
  let ranks := pairs.map fun p => p.1 + p.2
  have rankOrder : ranks.Pairwise (· < ·) := by
    apply List.pairwise_map.mpr
    apply ordered.imp
    intro p q h
    obtain ⟨first, second, different⟩ := h
    by_contra opposite
    have sameFirst : p.1 = q.1 := by omega
    have sameSecond : p.2 = q.2 := by omega
    exact different (Prod.ext sameFirst sameSecond)
  have size := strict_nat_list_length ranks (lo := 2 * lo) (hi := 2 * hi - 1) rankOrder
    (by
      intro r hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      obtain ⟨firstLow, secondLow, firstHigh, secondHigh⟩ := inside p hp
      omega)
  simp only [ranks, List.length_map] at size
  omega

/-- The total size of the fibers is exactly the original matching
length. Deduplication occurs only in the index set, not in the fibers. -/
theorem sum_blockPairFiber_lengths (blockOf : ℕ → ℕ) (pairs : List IndexPair) :
    (∑ q ∈ (compressedBlockPairs blockOf pairs).toFinset, (blockPairFiber blockOf q pairs).length) =
      pairs.length := by
  let ls := pairs.map (blockPair blockOf)
  have count := Multiset.toFinset_sum_count_eq (ls : Multiset IndexPair)
  change (∑ q ∈ ls.toFinset, Multiset.count q (ls : Multiset IndexPair)) = (ls : Multiset IndexPair).card at count
  rw [show (compressedBlockPairs blockOf pairs).toFinset = ls.toFinset by simp [compressedBlockPairs, ls]]
  simpa only [Multiset.coe_count, Multiset.coe_card, List.count_eq_countP, ls, List.countP_map,
    List.countP_eq_length_filter, List.filter_map, List.length_map, Function.comp_def,
    blockPairFiber] using count

#print axioms compressedBlockPairs_weak
#print axioms blockPairFiber_strict
#print axioms equalProjectedPairs_weakMatching
#print axioms weakIncreasingPairs_length_lt_twice
#print axioms sum_blockPairFiber_lengths

private theorem sum_projected_equal_charge {β : Type*} [DecidableEq β] (labels : ℕ → β)
    (blockOf : ℕ → ℕ) (pairs : List IndexPair) (cost : ℕ) :
    (∑ q ∈ (compressedBlockPairs blockOf pairs).toFinset,
      if labels q.1 = labels q.2 then cost else 0) =
      (equalProjectedPairs labels blockOf pairs).length * cost := by
  have filtered : (compressedBlockPairs blockOf pairs).toFinset.filter
      (fun q => labels q.1 = labels q.2) = (equalProjectedPairs labels blockOf pairs).toFinset := by
    ext q
    simp [equalProjectedPairs, and_comm]
  rw [← Finset.sum_filter, filtered, Finset.sum_const_nat (fun _ _ => rfl)]
  have nodup : (equalProjectedPairs labels blockOf pairs).Nodup := (List.nodup_dedup _).filter _
  rw [List.toFinset_card_of_nodup nodup]

/-- The exact three-way charging rule for R209 §5.2. The different-label
cost is charged at most once to each distinct projected pair; the
same-label cost and exceptional same-index cost may overlap. There is
no independence assumption on the two block words. The concrete
block-comparison bounds are the only premises. -/
theorem compressed_block_charge_bound {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (labels : ℕ → β) (indices : ℕ → γ) (blockOf : ℕ → ℕ) (pairs : List IndexPair)
    (ordinaryCost sameLabelCost sameIndexCost : ℕ)
    (localBound : ∀ q ∈ compressedBlockPairs blockOf pairs,
      (blockPairFiber blockOf q pairs).length ≤
        if labels q.1 = labels q.2 then
          if indices q.1 = indices q.2 then sameIndexCost else sameLabelCost
        else ordinaryCost) :
    pairs.length ≤ (compressedBlockPairs blockOf pairs).length * ordinaryCost +
      (equalProjectedPairs labels blockOf pairs).length * sameLabelCost +
      (equalProjectedPairs indices blockOf pairs).length * sameIndexCost := by
  let projected := compressedBlockPairs blockOf pairs
  have charge (q : IndexPair) (hq : q ∈ projected.toFinset) :
      (blockPairFiber blockOf q pairs).length ≤ ordinaryCost +
        (if labels q.1 = labels q.2 then sameLabelCost else 0) +
        (if indices q.1 = indices q.2 then sameIndexCost else 0) := by
    have cap := localBound q (List.mem_toFinset.mp hq)
    by_cases sameLabel : labels q.1 = labels q.2 <;> by_cases sameIndex : indices q.1 = indices q.2 <;>
      simp [sameLabel, sameIndex] at cap ⊢ <;> omega
  calc
    pairs.length = ∑ q ∈ projected.toFinset, (blockPairFiber blockOf q pairs).length :=
      (sum_blockPairFiber_lengths blockOf pairs).symm
    _ ≤ ∑ q ∈ projected.toFinset, (ordinaryCost +
          (if labels q.1 = labels q.2 then sameLabelCost else 0) +
          (if indices q.1 = indices q.2 then sameIndexCost else 0)) := Finset.sum_le_sum charge
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ => rfl)]
      have nodup : projected.Nodup := List.nodup_dedup _
      rw [List.toFinset_card_of_nodup nodup, sum_projected_equal_charge, sum_projected_equal_charge]

#print axioms compressed_block_charge_bound


end KiwiLean.R209
