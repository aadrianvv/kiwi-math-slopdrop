import KiwiLean.R209.AdjacentBatch

/-!
# R209: the interval geometry under parity tagging

The address of a position in blocks of length \`L\` is its natural
division by \`L\`. An equal tagged pair is neither inside a single
injective block nor between adjacent blocks. Therefore a nonempty
matching interval contains a complete block, and its block span costs
at most \(3|I|\) after multiplying by the block length.
-/

set_option autoImplicit false

namespace KiwiLean.R209

/-- Mathematical parity tag used for the recursive block word. -/
def parityTagged {α : Type*} (L : ℕ) (word : ℕ → α) (i : ℕ) : ℕ × α :=
  ((i / L) % 2, word i)

/-- Equal tagged letters at distinct positions have block indices at
least two apart. The underlying word is only assumed injective inside
each of its blocks. -/
theorem equal_tagged_blocks_are_nonadjacent {α : Type*} {L : ℕ} {word : ℕ → α}
    (uniqueWithin : ∀ {i j : ℕ}, i / L = j / L → word i = word j → i = j)
    {i j : ℕ} (different : i ≠ j) (sameTagged : parityTagged L word i = parityTagged L word j) :
    i / L + 2 ≤ j / L ∨ j / L + 2 ≤ i / L := by
  have sameParity : (i / L) % 2 = (j / L) % 2 := congrArg Prod.fst sameTagged
  have differentBlocks : i / L ≠ j / L := fun e => different (uniqueWithin e (congrArg Prod.snd sameTagged))
  omega

/-- The left and right addresses of a position in a nonempty half-open
interval lie in the stated half-open block interval. -/
theorem block_index_in_meeting_interval {L lo hi i : ℕ} (leftIn : lo ≤ i) (rightIn : i < hi) :
    lo / L ≤ i / L ∧ i / L < (hi - 1) / L + 1 := by
  exact ⟨Nat.div_le_div_right leftIn,
    Nat.lt_succ_of_le (Nat.div_le_div_right (show i ≤ hi - 1 by omega))⟩

/-- Two positions at least two blocks apart enclose a full block
inside their containing interval. -/
theorem full_block_between_far_positions {L lo hi i j : ℕ} (positive : 0 < L)
    (leftIn : lo ≤ i) (rightIn : j < hi) (far : i / L + 2 ≤ j / L) :
    ∃ b : ℕ, lo ≤ b * L ∧ (b + 1) * L ≤ hi := by
  let b := i / L + 1
  have beyondFirst : i < b * L := (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_self _)
  have byLast : (b + 1) * L ≤ j :=
    (Nat.mul_le_mul_right L far).trans (Nat.div_mul_le_self _ _)
  exact ⟨b, leftIn.trans beyondFirst.le, byLast.trans rightIn.le⟩

/-- Number of blocks meeting a nonempty interval \([lo,hi)\). -/
def blockMeetingWidth (L lo hi : ℕ) : ℕ :=
  (hi - 1) / L + 1 - lo / L

/-- At most two end blocks may be partial. -/
theorem blockMeetingWidth_le {L lo hi : ℕ} (positive : 0 < L) (loLtHi : lo < hi) :
    blockMeetingWidth L lo hi ≤ (hi - lo) / L + 2 := by
  let a := lo / L
  let b := (hi - 1) / L
  change b + 1 - a ≤ (hi - lo) / L + 2
  by_cases small : b ≤ a + 1
  · exact (show b + 1 - a ≤ 2 by omega).trans (Nat.le_add_left 2 _)
  · let middle := b - (a + 1)
    have middleEq : middle + (a + 1) = b := by dsimp [middle]; omega
    have split : middle * L + (a + 1) * L = b * L := by rw [← Nat.add_mul, middleEq]
    have start : lo < (a + 1) * L := (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_self _)
    have ending : b * L ≤ hi - 1 := Nat.div_mul_le_self _ _
    have bound : middle ≤ (hi - lo) / L :=
      (Nat.le_div_iff_mul_le positive).mpr (by omega)
    dsimp [middle] at bound
    omega

/-- A nonempty parity-tagged matching forces the interval to pay for
one full block. Its projected block span then has scaled length
at most three times the length of the original interval. -/
theorem tagged_matching_interval_budget {α : Type*} {L lo hi : ℕ} {word : ℕ → α}
    (positive : 0 < L)
    (uniqueWithin : ∀ {i j : ℕ}, i / L = j / L → word i = word j → i = j)
    {pairs : List IndexPair} (nonempty : pairs ≠ [])
    (valid : MatchesIn (parityTagged L word) lo hi pairs) :
    L ≤ hi - lo ∧ blockMeetingWidth L lo hi * L ≤ 3 * (hi - lo) := by
  obtain ⟨p, hp⟩ : ∃ p, p ∈ pairs := by
    cases pairs with
    | nil => exact (nonempty rfl).elim
    | cons p rest => exact ⟨p, List.mem_cons_self ..⟩
  obtain ⟨firstLow, secondLow, firstHigh, secondHigh, different, sameTagged⟩ := valid p hp
  have gap := equal_tagged_blocks_are_nonadjacent uniqueWithin different sameTagged
  have full : ∃ b : ℕ, lo ≤ b * L ∧ (b + 1) * L ≤ hi := gap.elim
    (full_block_between_far_positions positive firstLow secondHigh)
    (full_block_between_far_positions positive secondLow firstHigh)
  obtain ⟨b, afterLo, beforeHi⟩ := full
  have enough : L ≤ hi - lo := by
    rw [Nat.add_mul, Nat.one_mul] at beforeHi
    omega
  refine ⟨enough, ?_⟩
  have upper := blockMeetingWidth_le positive (firstLow.trans_lt firstHigh)
  calc
    blockMeetingWidth L lo hi * L ≤ ((hi - lo) / L + 2) * L := Nat.mul_le_mul_right L upper
    _ = (hi - lo) / L * L + 2 * L := Nat.add_mul _ _ _
    _ ≤ (hi - lo) + 2 * (hi - lo) :=
      Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_left 2 enough)
    _ = 3 * (hi - lo) := by omega

#print axioms equal_tagged_blocks_are_nonadjacent
#print axioms tagged_matching_interval_budget

end KiwiLean.R209
