import KiwiLean.R209.BlockIntervals
import KiwiLean.R209.BlockProjection

/-!
# R209: block charging within a parity-tagged interval

Keep both projected weak matchings, not merely their lengths. The
recursive and auxiliary caps then apply to the same meeting-block
interval, and the ordinary charge is at most twice its width.
-/

set_option autoImplicit false

namespace KiwiLean.R209

/-- Convert a nonempty tagged matching into the two weak matchings used
to charge the equal-label and equal-index fibers. -/
theorem tagged_weakMatching_block_charge {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {L lo hi : ℕ} (positive : 0 < L) (word : ℕ → α)
    (uniqueWithin : ∀ {i j : ℕ}, i / L = j / L → word i = word j → i = j)
    (labels : ℕ → β) (indices : ℕ → γ) {pairs : List IndexPair}
    (nonempty : pairs ≠ []) (ordered : WeakIncreasingPairs pairs)
    (valid : MatchesIn (parityTagged L word) lo hi pairs)
    (ordinaryCost sameLabelCost sameIndexCost : ℕ)
    (localBound : ∀ q ∈ compressedBlockPairs (fun i => i / L) pairs,
      StrictIncreasingPairs (blockPairFiber (fun i => i / L) q pairs) →
        (blockPairFiber (fun i => i / L) q pairs).length ≤
          if labels q.1 = labels q.2 then
            if indices q.1 = indices q.2 then sameIndexCost else sameLabelCost
          else ordinaryCost) :
    let blockOf := fun i => i / L
    let jLo := lo / L
    let jHi := (hi - 1) / L + 1
    let width := blockMeetingWidth L lo hi
    let sameLabelPairs := equalProjectedPairs labels blockOf pairs
    let sameIndexPairs := equalProjectedPairs indices blockOf pairs
    L ≤ hi - lo ∧ width * L ≤ 3 * (hi - lo) ∧
      WeakIncreasingPairs sameLabelPairs ∧ MatchesIn labels jLo jHi sameLabelPairs ∧
      WeakIncreasingPairs sameIndexPairs ∧ MatchesIn indices jLo jHi sameIndexPairs ∧
      pairs.length ≤ 2 * width * ordinaryCost + sameLabelPairs.length * sameLabelCost +
        sameIndexPairs.length * sameIndexCost := by
  let blockOf := fun i => i / L
  let jLo := lo / L
  let jHi := (hi - 1) / L + 1
  let width := blockMeetingWidth L lo hi
  have mono : Monotone blockOf := fun _ _ h => Nat.div_le_div_right h
  have uniqueTagged {i j : ℕ} (blockEq : blockOf i = blockOf j)
      (letterEq : parityTagged L word i = parityTagged L word j) : i = j :=
    uniqueWithin blockEq (congrArg Prod.snd letterEq)
  have differentBlocks : ∀ p ∈ pairs, blockOf p.1 ≠ blockOf p.2 := by
    intro p hp sameBlock
    obtain ⟨_, _, _, _, different, equalLetters⟩ := valid p hp
    exact different (uniqueTagged sameBlock equalLetters)
  have inside : ∀ p ∈ pairs,
      jLo ≤ blockOf p.1 ∧ jLo ≤ blockOf p.2 ∧ blockOf p.1 < jHi ∧ blockOf p.2 < jHi := by
    intro p hp
    obtain ⟨lo₁, lo₂, hi₁, hi₂, _, _⟩ := valid p hp
    obtain ⟨a, b⟩ := block_index_in_meeting_interval (L := L) lo₁ hi₁
    obtain ⟨c, d⟩ := block_index_in_meeting_interval (L := L) lo₂ hi₂
    exact ⟨a, c, b, d⟩
  obtain ⟨p, hp⟩ : ∃ p, p ∈ pairs := by
    cases pairs with
    | nil => exact (nonempty rfl).elim
    | cons p rest => exact ⟨p, List.mem_cons_self ..⟩
  have nonemptyWindow : jLo < jHi := (inside p hp).1.trans_lt (inside p hp).2.2.1
  have projectedInside : ∀ q ∈ compressedBlockPairs blockOf pairs,
      jLo ≤ q.1 ∧ jLo ≤ q.2 ∧ q.1 < jHi ∧ q.2 < jHi := by
    intro q hq
    obtain ⟨p', hp', rfl⟩ := mem_compressedBlockPairs.mp hq
    exact inside p' hp'
  have projectedLength : (compressedBlockPairs blockOf pairs).length ≤ 2 * width :=
    (weakIncreasingPairs_length_lt_twice (compressedBlockPairs_weak mono ordered)
      nonemptyWindow projectedInside).le
  obtain ⟨oneBlock, widthCost⟩ := tagged_matching_interval_budget positive uniqueWithin nonempty valid
  obtain ⟨labelWeak, labelMatches⟩ :=
    equalProjectedPairs_weakMatching labels mono ordered inside differentBlocks
  obtain ⟨indexWeak, indexMatches⟩ :=
    equalProjectedPairs_weakMatching indices mono ordered inside differentBlocks
  have charge := compressed_block_charge_bound labels indices blockOf pairs
    ordinaryCost sameLabelCost sameIndexCost
    (fun q hq => localBound q hq (blockPairFiber_strict uniqueTagged ordered valid q))
  exact ⟨oneBlock, widthCost, labelWeak, labelMatches, indexWeak, indexMatches,
    charge.trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_right ordinaryCost projectedLength) _) _)⟩

#print axioms tagged_weakMatching_block_charge

end KiwiLean.R209
