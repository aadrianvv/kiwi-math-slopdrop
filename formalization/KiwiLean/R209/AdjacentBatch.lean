import Mathlib.Data.List.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-!
# R209: adjacent subsequence bounds control a strict self-matching

Positions are zero-based, and all intervals are half-open. An adjacent
comparison is expressed by the bound on each ordered common-subsequence
witness; this is the same condition as the corresponding bound on LCS.

In the batch proof, retain two lower charges, one for each alternating
family of spans. A first batch occupying `[a,e)` hands the second
charge to the next batch and updates the first charge to `e`. This is
why the total charge is at most twice the interval length even though
the spans of neighboring batches may overlap.
-/

set_option autoImplicit false

namespace KiwiLean.R209

abbrev IndexPair := ℕ × ℕ

/-- Both coordinates increase strictly, i.e. the list identifies an
ordered common-subsequence witness if corresponding letters agree. -/
def StrictIncreasingPairs (pairs : List IndexPair) : Prop :=
  pairs.Pairwise fun p q => p.1 < q.1 ∧ p.2 < q.2

/-- The order on weak-pair lists permits either coordinate to repeat, but
never both for the same two pairs. -/
def WeakIncreasingPairs (pairs : List IndexPair) : Prop :=
  pairs.Pairwise fun p q => p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧ p ≠ q

/-- A nonidentity matching uses distinct positions within each pair
and equal letters at the two positions. A position on one side may
also occur on the other side elsewhere in the list. -/
def MatchesIn {α : Type*} (word : ℕ → α) (lo hi : ℕ) (pairs : List IndexPair) : Prop :=
  ∀ p ∈ pairs,
    lo ≤ p.1 ∧ lo ≤ p.2 ∧ p.1 < hi ∧ p.2 < hi ∧ p.1 ≠ p.2 ∧ word p.1 = word p.2

/-- A rational adjacent-comparison cap, stored without division. A
witness of length h in consecutive substrings with combined length m
must satisfy h·denominator < m·numerator. Words are observed only on
positions below n, so values of the indexing function outside its length
are irrelevant. -/
def AdjacentMatchingCap {α : Type*} (word : ℕ → α) (n numerator denominator : ℕ) : Prop :=
  ∀ {a b c : ℕ}, a < b → b < c → c ≤ n →
    ∀ pairs : List IndexPair, StrictIncreasingPairs pairs →
      (∀ p ∈ pairs, a ≤ p.1 ∧ p.1 < b ∧ b ≤ p.2 ∧ p.2 < c ∧ word p.1 = word p.2) →
      pairs.length * denominator < (c - a) * numerator

private theorem pairwise_members_comparable {α : Type*} {R : α → α → Prop}
    {xs : List α} (ordered : xs.Pairwise R) {p q : α} (hp : p ∈ xs) (hq : q ∈ xs)
    (distinct : p ≠ q) : R p q ∨ R q p := by
  induction xs with
  | nil => simp at hp
  | cons a xs ih =>
    obtain ⟨toAll, tail⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp hp with first | pRest <;> rcases List.mem_cons.mp hq with second | qRest
    · exact (distinct (first.trans second.symm)).elim
    · subst p
      exact Or.inl (toAll q qRest)
    · subst q
      exact Or.inr (toAll p pRest)
    · exact ih tail pRest qRest

private theorem filter_length_partition {α : Type*} (xs : List α) (test : α → Bool) :
    (xs.filter test).length + (xs.filter (fun x => !(test x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : test a <;> simp [h] at * <;> omega

/-- Two-charge invariant for oriented strict lists. A tail can start
later on one side than on the other; the total charge is the sum of
the lengths still available on the two sides. -/
private theorem orientedStrict_twoCharges {α : Type*} {word : ℕ → α}
    {n numerator denominator : ℕ} (adjacent : AdjacentMatchingCap word n numerator denominator)
    (pairs : List IndexPair) {loFirst loSecond hi : ℕ}
    (hiIn : hi ≤ n) (ordered : StrictIncreasingPairs pairs)
    (valid : ∀ p ∈ pairs, loFirst ≤ p.1 ∧ loSecond ≤ p.2 ∧ p.1 < p.2 ∧ p.2 < hi ∧
      word p.1 = word p.2) :
    pairs.length * denominator ≤ ((hi - loFirst) + (hi - loSecond)) * numerator := by
  induction lengthEq : pairs.length using Nat.strong_induction_on
    generalizing pairs loFirst loSecond with
  | h m shorter =>
    cases pairs with
    | nil =>
      rw [← lengthEq]
      simp
    | cons first rest =>
      let pairs := first :: rest
      let test (p : IndexPair) : Bool := decide (p.1 < first.2)
      let batch := pairs.filter test
      let tail := pairs.filter (fun p => !(test p))
      let finish := batch.toFinset.sup (fun p => p.2 + 1)
      have initial := valid first (by simp)
      have firstIn : first ∈ batch := by simp [batch, pairs, test, initial.2.2.1]
      have spans (p : IndexPair) (hp : p ∈ batch) : p ∈ pairs ∧ p.1 < first.2 := by
        simpa [batch, test] using List.mem_filter.mp hp
      have remainder (p : IndexPair) (hp : p ∈ tail) : p ∈ pairs ∧ first.2 ≤ p.1 := by
        simpa [tail, test, Nat.not_lt] using List.mem_filter.mp hp
      have finishLeHi : finish ≤ hi := by
        apply Finset.sup_le
        intro p hp
        have batchMem : p ∈ batch := List.mem_toFinset.mp hp
        have inside := (valid p (spans p batchMem).1).2.2.2.1
        omega
      have eachSecondLeFinish (p : IndexPair) (hp : p ∈ batch) : p.2 + 1 ≤ finish :=
        Finset.le_sup (f := fun p : IndexPair => p.2 + 1) (List.mem_toFinset.mpr hp)
      have finishGtSplit : first.2 < finish := by
        have h := eachSecondLeFinish first firstIn
        omega
      have batchOrdered : StrictIncreasingPairs batch := ordered.filter test
      have batchValid (p : IndexPair) (hp : p ∈ batch) :
          first.1 ≤ p.1 ∧ p.1 < first.2 ∧ first.2 ≤ p.2 ∧ p.2 < finish ∧ word p.1 = word p.2 := by
        have ⟨belongs, before⟩ := spans p hp
        have inside := valid p belongs
        have upper := eachSecondLeFinish p hp
        have start : first.1 ≤ p.1 ∧ first.2 ≤ p.2 := by
          rcases List.mem_cons.mp belongs with rfl | later
          · exact ⟨le_rfl, le_rfl⟩
          · have increasing := (List.pairwise_cons.mp ordered).1 p later
            exact ⟨increasing.1.le, increasing.2.le⟩
        exact ⟨start.1, before, start.2, by omega, inside.2.2.2.2⟩
      have batchCost : batch.length * denominator ≤ (finish - first.1) * numerator :=
        (adjacent initial.2.2.1 finishGtSplit (finishLeHi.trans hiIn) batch batchOrdered batchValid).le
      have tailOrdered : StrictIncreasingPairs tail := ordered.filter (fun p => !(test p))
      have tailValid (q : IndexPair) (hq : q ∈ tail) :
          loSecond ≤ q.1 ∧ finish ≤ q.2 ∧ q.1 < q.2 ∧ q.2 < hi ∧ word q.1 = word q.2 := by
        have ⟨belongs, after⟩ := remainder q hq
        have inside := valid q belongs
        have allBefore : finish ≤ q.2 := by
          apply Finset.sup_le
          intro p hp
          have ⟨pIn, before⟩ := spans p (List.mem_toFinset.mp hp)
          have pLtQ := before.trans_le after
          rcases pairwise_members_comparable ordered pIn belongs
            (fun same => (Nat.ne_of_lt pLtQ) (congrArg Prod.fst same)) with increasing | reverse
          · exact increasing.2
          · exact (Nat.not_lt_of_ge pLtQ.le reverse.1).elim
        exact ⟨initial.2.1.trans after, allBefore, inside.2.2.1, inside.2.2.2.1, inside.2.2.2.2⟩
      have lengths : batch.length + tail.length = (first :: rest).length := filter_length_partition pairs test
      have nonempty : 0 < batch.length := by
        apply List.length_pos_iff.mpr
        intro empty
        simp [empty] at firstIn
      have shorterTail : tail.length < m := by omega
      have tailCost := shorter tail.length shorterTail tail (loFirst := loSecond) (loSecond := finish)
        tailOrdered tailValid rfl
      rw [← lengthEq]
      calc
        (first :: rest).length * denominator = batch.length * denominator + tail.length * denominator := by
          rw [← lengths, Nat.add_mul]
        _ ≤ (finish - first.1) * numerator + ((hi - loSecond) + (hi - finish)) * numerator :=
          Nat.add_le_add batchCost tailCost
        _ = ((finish - first.1) + ((hi - loSecond) + (hi - finish))) * numerator :=
          (Nat.add_mul _ _ _).symm
        _ ≤ ((hi - loFirst) + (hi - loSecond)) * numerator :=
          Nat.mul_le_mul_right _ (by have := initial.2.2.1.trans finishGtSplit; omega)

/-- Orient a nonidentity pair with the earlier index first. -/
def earlierFirst (p : IndexPair) : IndexPair :=
  (min p.1 p.2, max p.1 p.2)

private theorem earlierFirst_strictMono {p q : IndexPair} (h : p.1 < q.1 ∧ p.2 < q.2) :
    (earlierFirst p).1 < (earlierFirst q).1 ∧ (earlierFirst p).2 < (earlierFirst q).2 := by
  refine ⟨lt_min ?_ ?_, max_lt ?_ ?_⟩
  · exact (min_le_left _ _).trans_lt h.1
  · exact (min_le_right _ _).trans_lt h.2
  · exact h.1.trans_le (le_max_left _ _)
  · exact h.2.trans_le (le_max_right _ _)

/-- The strict-list conclusion of R209 §2, with no disjointness
assumption between the used positions on the two sides. -/
theorem strictMatching_bound_of_adjacentCap {α : Type*} {word : ℕ → α}
    {n numerator denominator lo hi : ℕ} (adjacent : AdjacentMatchingCap word n numerator denominator)
    (hiIn : hi ≤ n) {pairs : List IndexPair}
    (strict : StrictIncreasingPairs pairs) (valid : MatchesIn word lo hi pairs) :
    pairs.length * denominator ≤ 2 * (hi - lo) * numerator := by
  let oriented := pairs.map earlierFirst
  have orientedStrict : StrictIncreasingPairs oriented :=
    (List.pairwise_map.mpr (strict.imp earlierFirst_strictMono))
  have orientedValid (q : IndexPair) (hq : q ∈ oriented) :
      lo ≤ q.1 ∧ lo ≤ q.2 ∧ q.1 < q.2 ∧ q.2 < hi ∧ word q.1 = word q.2 := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    obtain ⟨firstLow, secondLow, firstHigh, secondHigh, different, letters⟩ := valid p hp
    by_cases earlier : p.1 ≤ p.2
    · simpa only [earlierFirst, min_eq_left earlier, max_eq_right earlier] using
        (show lo ≤ p.1 ∧ lo ≤ p.2 ∧ p.1 < p.2 ∧ p.2 < hi ∧ word p.1 = word p.2 from
          ⟨firstLow, secondLow, lt_of_le_of_ne earlier different, secondHigh, letters⟩)
    · have swapped : p.2 < p.1 := Nat.lt_of_not_ge earlier
      simpa only [earlierFirst, min_eq_right swapped.le, max_eq_left swapped.le] using
        (show lo ≤ p.2 ∧ lo ≤ p.1 ∧ p.2 < p.1 ∧ p.1 < hi ∧ word p.2 = word p.1 from
          ⟨secondLow, firstLow, swapped, firstHigh, letters.symm⟩)
  simpa only [oriented, List.length_map, Nat.two_mul] using
    orientedStrict_twoCharges adjacent oriented hiIn orientedStrict orientedValid

#print axioms strictMatching_bound_of_adjacentCap

end KiwiLean.R209
