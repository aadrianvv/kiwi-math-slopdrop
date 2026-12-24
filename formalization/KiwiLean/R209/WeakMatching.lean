import KiwiLean.R209.AdjacentBatch

/-!
# R209: the weak-matching cap with the exact repeat charge

Keep the first pair and each successor whose step from its immediate
predecessor raises both coordinates. If a distinct step repeats a
coordinate, its other coordinate increases by at least the separation
of equal letters. The charge is paid by the decrease of the sum of
the remaining distances to the interval's upper endpoint.
-/

set_option autoImplicit false

namespace KiwiLean.R209

/-- A one-letter adjacent witness forbids equal letters with distance
less than the scale. This also handles the integral threshold exactly:
the adjacent condition is strict. -/
theorem equalLetter_separation_of_adjacentCap {α : Type*} {word : ℕ → α}
    {n scale a b : ℕ} (adjacent : AdjacentMatchingCap word n 1 scale)
    (ordered : a < b) (inWord : b < n) (equalLetter : word a = word b) :
    scale ≤ b - a := by
  have onePair : StrictIncreasingPairs [(a, b)] := by simp [StrictIncreasingPairs]
  have fits (p : IndexPair) (hp : p ∈ [(a, b)]) :
      a ≤ p.1 ∧ p.1 < b ∧ b ≤ p.2 ∧ p.2 < b + 1 ∧ word p.1 = word p.2 := by
    have same := List.mem_singleton.mp hp
    subst p
    exact ⟨le_rfl, ordered, le_rfl, Nat.lt_succ_self _, equalLetter⟩
  have charge := adjacent ordered (Nat.lt_succ_self b) (by omega : b + 1 ≤ n) [(a, b)] onePair fits
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.one_mul, Nat.mul_one] at charge
  omega

private def advancesBoth (p q : IndexPair) : Prop :=
  p.1 < q.1 ∧ p.2 < q.2

private instance decAdvancesBoth (p q : IndexPair) : Decidable (advancesBoth p q) :=
  inferInstanceAs (Decidable (p.1 < q.1 ∧ p.2 < q.2))

private def thinAfter (previous : IndexPair) : List IndexPair → List IndexPair
  | [] => []
  | next :: rest =>
    if advancesBoth previous next then next :: thinAfter next rest else thinAfter next rest

/-- Precisely the first pair and successors advancing both coordinates
from their original immediate predecessor. -/
def thinWeakPairs : List IndexPair → List IndexPair
  | [] => []
  | first :: rest => first :: thinAfter first rest

private theorem thinAfter_sublist (previous : IndexPair) (pairs : List IndexPair) :
    List.Sublist (thinAfter previous pairs) pairs := by
  induction pairs generalizing previous with
  | nil => exact List.Sublist.slnil
  | cons p rest ih =>
    by_cases h : advancesBoth previous p
    · simp only [thinAfter, ite_eq_left h]
      exact List.Sublist.cons_cons p (ih p)
    · simp only [thinAfter, ite_eq_right h]
      exact List.Sublist.cons p (ih p)

/-- Thinning does not create any new pairs or reorder the old ones. -/
theorem thinWeakPairs_sublist (pairs : List IndexPair) : List.Sublist (thinWeakPairs pairs) pairs := by
  cases pairs with
  | nil => exact List.Sublist.slnil
  | cons p rest => exact List.Sublist.cons_cons p (thinAfter_sublist p rest)

private theorem thinAfter_order (previous : IndexPair) (pairs : List IndexPair)
    (weak : WeakIncreasingPairs (previous :: pairs)) :
    StrictIncreasingPairs (thinAfter previous pairs) ∧
      ∀ p ∈ thinAfter previous pairs, advancesBoth previous p := by
  induction pairs generalizing previous with
  | nil => simp [thinAfter, StrictIncreasingPairs]
  | cons q rest ih =>
    obtain ⟨firstToAll, tailWeak⟩ := List.pairwise_cons.mp weak
    obtain ⟨tailStrict, qToKept⟩ := ih q tailWeak
    have step := firstToAll q (List.mem_cons_self ..)
    by_cases advance : advancesBoth previous q
    · simp only [thinAfter, ite_eq_left advance]
      refine ⟨List.pairwise_cons.mpr ⟨qToKept, tailStrict⟩, ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | keep
      · exact advance
      · have tail := qToKept p keep
        exact ⟨advance.1.trans tail.1, advance.2.trans tail.2⟩
    · simp only [thinAfter, ite_eq_right advance]
      refine ⟨tailStrict, ?_⟩
      intro p hp
      have tail := qToKept p hp
      exact ⟨step.1.trans_lt tail.1, step.2.1.trans_lt tail.2⟩

/-- An old weak ordering becomes strict in both coordinates after this
exact predecessor-based thinning. -/
theorem thinWeakPairs_strict {pairs : List IndexPair} (weak : WeakIncreasingPairs pairs) :
    StrictIncreasingPairs (thinWeakPairs pairs) := by
  cases pairs with
  | nil => exact List.Pairwise.nil
  | cons p rest =>
    obtain ⟨tailStrict, firstToTail⟩ := thinAfter_order p rest weak
    exact List.pairwise_cons.mpr ⟨firstToTail, tailStrict⟩

private def remainingCharge (hi : ℕ) (p : IndexPair) : ℕ :=
  (hi - p.1) + (hi - p.2)

private theorem dropped_step_pays_scale {α : Type*} {word : ℕ → α} {n scale hi : ℕ}
    (adjacent : AdjacentMatchingCap word n 1 scale) (hiIn : hi ≤ n)
    {p q : IndexPair} (step : p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧ p ≠ q)
    (pFirst : p.1 < hi) (pSecond : p.2 < hi) (qFirst : q.1 < hi) (qSecond : q.2 < hi)
    (pMatch : word p.1 = word p.2) (qMatch : word q.1 = word q.2)
    (dropStep : ¬ advancesBoth p q) :
    scale + remainingCharge hi q ≤ remainingCharge hi p := by
  by_cases firstSame : p.1 = q.1
  · have secondStrict : p.2 < q.2 :=
      lt_of_le_of_ne step.2.1 (fun same => step.2.2 (Prod.ext firstSame same))
    have equalSecond : word p.2 = word q.2 :=
      pMatch.symm.trans ((congrArg word firstSame).trans qMatch)
    have separated := equalLetter_separation_of_adjacentCap adjacent secondStrict
      (qSecond.trans_le hiIn) equalSecond
    unfold remainingCharge
    omega
  · have firstStrict := lt_of_le_of_ne step.1 firstSame
    have secondSame : p.2 = q.2 :=
      le_antisymm step.2.1 (le_of_not_gt (fun secondStrict => dropStep ⟨firstStrict, secondStrict⟩))
    have equalFirst : word p.1 = word q.1 :=
      pMatch.trans ((congrArg word secondSame).trans qMatch.symm)
    have separated := equalLetter_separation_of_adjacentCap adjacent firstStrict
      (qFirst.trans_le hiIn) equalFirst
    unfold remainingCharge
    omega

private theorem thinAfter_charge {α : Type*} {word : ℕ → α} {n scale lo hi : ℕ}
    (adjacent : AdjacentMatchingCap word n 1 scale) (hiIn : hi ≤ n)
    (previous : IndexPair) (pairs : List IndexPair)
    (weak : WeakIncreasingPairs (previous :: pairs))
    (valid : MatchesIn word lo hi (previous :: pairs)) :
    pairs.length * scale ≤ (thinAfter previous pairs).length * scale + remainingCharge hi previous := by
  induction pairs generalizing previous with
  | nil => simp [thinAfter]
  | cons q rest ih =>
    obtain ⟨firstToAll, tailWeak⟩ := List.pairwise_cons.mp weak
    have tailValid : MatchesIn word lo hi (q :: rest) :=
      fun x h => valid x (List.mem_cons_of_mem _ h)
    have tailCost := ih q tailWeak tailValid
    have step := firstToAll q (List.mem_cons_self ..)
    obtain ⟨_, _, pFirst, pSecond, _, pMatch⟩ := valid previous (List.mem_cons_self ..)
    obtain ⟨_, _, qFirst, qSecond, _, qMatch⟩ := tailValid q (List.mem_cons_self ..)
    by_cases advance : advancesBoth previous q
    · have potential : remainingCharge hi q ≤ remainingCharge hi previous := by
        unfold remainingCharge
        omega
      simp only [thinAfter, ite_eq_left advance, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · have paid := dropped_step_pays_scale adjacent hiIn step pFirst pSecond qFirst qSecond pMatch qMatch advance
      simp only [thinAfter, ite_eq_right advance, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- R209 (2), with the sharper constant four noted in the manuscript.
The scale \(p^2\) is explicit: the theorem even works for arbitrary
natural scale. The interval length is \`hi-lo\`, and the two sides
need not be disjoint or separately injective. -/
theorem weakMatching_bound_of_adjacentCap {α : Type*} {word : ℕ → α}
    {n scale lo hi : ℕ} (adjacent : AdjacentMatchingCap word n 1 scale)
    (hiIn : hi ≤ n) {pairs : List IndexPair}
    (weak : WeakIncreasingPairs pairs) (valid : MatchesIn word lo hi pairs) :
    pairs.length * scale ≤ 4 * (hi - lo) := by
  have keptValid : MatchesIn word lo hi (thinWeakPairs pairs) :=
    fun p h => valid p ((thinWeakPairs_sublist pairs).subset h)
  have strictCost := strictMatching_bound_of_adjacentCap adjacent hiIn (thinWeakPairs_strict weak) keptValid
  simp only [Nat.mul_one] at strictCost
  cases pairs with
  | nil => simp
  | cons p rest =>
    have tailCost := thinAfter_charge adjacent hiIn p rest weak valid
    obtain ⟨firstLow, secondLow, _, _, _, _⟩ := valid p (List.mem_cons_self ..)
    have remaining : remainingCharge hi p ≤ 2 * (hi - lo) := by
      unfold remainingCharge
      omega
    simp only [thinWeakPairs, List.length_cons, Nat.add_mul, Nat.one_mul] at strictCost ⊢
    omega

/-- Literal parameterization used by the auxiliary word in R209. -/
theorem weakMatching_bound_of_adjacentCap_sq {α : Type*} {word : ℕ → α}
    {n p lo hi : ℕ} (adjacent : AdjacentMatchingCap word n 1 (p ^ 2))
    (hiIn : hi ≤ n) {pairs : List IndexPair}
    (weak : WeakIncreasingPairs pairs) (valid : MatchesIn word lo hi pairs) :
    pairs.length * p ^ 2 ≤ 4 * (hi - lo) :=
  weakMatching_bound_of_adjacentCap adjacent hiIn weak valid

/-- Converse at the witness level: strictly matched adjacent
substrings give exactly an admissible weak matching on their union. -/
theorem weakMatching_data_of_adjacent_witness {α : Type*} {word : ℕ → α}
    {a b c : ℕ} (aLtB : a < b) (bLtC : b < c) {pairs : List IndexPair}
    (ordered : StrictIncreasingPairs pairs)
    (fits : ∀ p ∈ pairs, a ≤ p.1 ∧ p.1 < b ∧ b ≤ p.2 ∧ p.2 < c ∧ word p.1 = word p.2) :
    WeakIncreasingPairs pairs ∧ MatchesIn word a c pairs := by
  refine ⟨ordered.imp ?_, ?_⟩
  · intro p q h
    exact ⟨h.1.le, h.2.le, fun same => (Nat.ne_of_lt h.1) (congrArg Prod.fst same)⟩
  · intro p hp
    obtain ⟨leftLow, leftHigh, rightLow, rightHigh, equalLetters⟩ := fits p hp
    exact ⟨leftLow, aLtB.le.trans rightLow, leftHigh.trans bLtC, rightHigh,
      Nat.ne_of_lt (leftHigh.trans_le rightLow), equalLetters⟩

#print axioms weakMatching_bound_of_adjacentCap
#print axioms weakMatching_data_of_adjacent_witness

end KiwiLean.R209
