import KiwiLean.R190.InfiniteTailFusion
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Finite.Lattice

/-!
# Galvin's finite-prefix lemma on an arbitrary infinite subset of ℕ

A tail *accepts* a finite set if every infinite refinement, when
appended to that set, has a listed initial segment. A tail *rejects*
if no infinite refinement accepts it. The first fusion decides every
finite test below each selected point. The second keeps all installed
tests rejected: infinitely many accepting next points would themselves
form an accepting refinement of an already rejected test.
-/

set_option autoImplicit false

namespace KiwiLean.R190.Galvin

open Set
open KiwiLean.R190.TailFusion

/-- Every member of the finite initial segment precedes every remaining point. -/
def InitialSegment (s : Finset ℕ) (X : Set ℕ) : Prop :=
  (s : Set ℕ) ⊆ X ∧ ∀ a ∈ s, ∀ b ∈ X, b ∉ s → a < b

def HasPrefix (F : Set (Finset ℕ)) (X : Set ℕ) : Prop :=
  ∃ s ∈ F, InitialSegment s X

def Accepts (F : Set (Finset ℕ)) (s : Finset ℕ) (tail : Set ℕ) : Prop :=
  ∀ Y : Set ℕ, Y.Infinite → Y ⊆ tail → HasPrefix F ((s : Set ℕ) ∪ Y)

def Rejects (F : Set (Finset ℕ)) (s : Finset ℕ) (tail : Set ℕ) : Prop :=
  ∀ U : Set ℕ, U.Infinite → U ⊆ tail → ¬ Accepts F s U

def Decides (F : Set (Finset ℕ)) (s : Finset ℕ) (tail : Set ℕ) : Prop :=
  Accepts F s tail ∨ Rejects F s tail

theorem Accepts.of_subset {F : Set (Finset ℕ)} {s : Finset ℕ} {U T : Set ℕ}
    (accepted : Accepts F s T) (included : U ⊆ T) : Accepts F s U :=
  fun Y inf sub => accepted Y inf (sub.trans included)

theorem Rejects.of_subset {F : Set (Finset ℕ)} {s : Finset ℕ} {U T : Set ℕ}
    (rejected : Rejects F s T) (included : U ⊆ T) : Rejects F s U :=
  fun Y inf sub => rejected Y inf (sub.trans included)

theorem Decides.of_subset {F : Set (Finset ℕ)} {s : Finset ℕ} {U T : Set ℕ}
    (decided : Decides F s T) (included : U ⊆ T) : Decides F s U :=
  decided.elim (fun h => Or.inl (h.of_subset included)) (fun h => Or.inr (h.of_subset included))

/-- Throwing away finitely many small natural numbers preserves infinitude. -/
theorem infinite_above {T : Set ℕ} (infinite : T.Infinite) (a : ℕ) :
    (T ∩ Ioi a).Infinite := by
  have almostAll := infinite.sdiff (Finset.range (a + 1)).finite_toSet
  refine almostAll.mono ?_
  intro b hb
  refine ⟨hb.1, ?_⟩
  have notBelow : ¬ b < a + 1 := fun low => hb.2 (Finset.mem_range.mpr low)
  exact Nat.lt_of_succ_le (Nat.le_of_not_gt notBelow)

theorem exists_deciding_thinning (F : Set (Finset ℕ)) (s : Finset ℕ)
    {T : Set ℕ} (infinite : T.Infinite) :
    ∃ U : Set ℕ, U.Infinite ∧ U ⊆ T ∧ Decides F s U := by
  classical
  by_cases existsAccept : ∃ U : Set ℕ, U.Infinite ∧ U ⊆ T ∧ Accepts F s U
  · obtain ⟨U, inf, sub, accepts⟩ := existsAccept
    exact ⟨U, inf, sub, Or.inl accepts⟩
  · exact ⟨T, infinite, Subset.rfl, Or.inr
      (fun U inf sub accepts => existsAccept ⟨U, inf, sub, accepts⟩)⟩

private theorem exists_finite_deciding_thinning (F : Set (Finset ℕ))
    (tests : Finset (Finset ℕ)) {T : Set ℕ} (infinite : T.Infinite) :
    ∃ U : Set ℕ, U.Infinite ∧ U ⊆ T ∧ ∀ s ∈ tests, Decides F s U := by
  classical
  induction tests using Finset.induction_on generalizing T with
  | empty => exact ⟨T, infinite, Subset.rfl, by simp⟩
  | insert s tests _ ih =>
    obtain ⟨U, infU, subU, decided⟩ := ih infinite
    obtain ⟨V, infV, subV, decideS⟩ := exists_deciding_thinning F s infU
    refine ⟨V, infV, subV.trans subU, ?_⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | inTests
    · exact decideS
    · exact (decided _ inTests).of_subset subV

/-- Decision is synchronized at every cutoff in the same infinite set. -/
def DecidesAtCutoffs (F : Set (Finset ℕ)) (X : Set ℕ) : Prop :=
  ∀ a ∈ X, ∀ s : Finset ℕ, (s : Set ℕ) ⊆ X →
    (∀ b ∈ s, b ≤ a) → Decides F s (X ∩ Ioi a)

private def DecidedTests (F : Set (Finset ℕ)) (installed : Finset ℕ) (tail : Set ℕ) : Prop :=
  ∀ s ⊆ installed, Decides F s tail

private theorem deciding_successor (F : Set (Finset ℕ)) {A : Set ℕ}
    (old : Stage A (DecidedTests F)) : Nonempty (Successor old) := by
  classical
  obtain ⟨a, aIn⟩ := old.infinite.nonempty
  obtain ⟨U, infU, subU, decides⟩ :=
    exists_finite_deciding_thinning F (insert a old.installed).powerset (infinite_above old.infinite a)
  refine ⟨⟨⟨insert a old.installed, U, ?_, ?_, infU, ?_, ?_⟩, a, aIn, rfl, subU⟩⟩
  · intro b hb
    rcases Finset.mem_insert.mp hb with rfl | inOld
    · exact old.tailInside aIn
    · exact old.prefixInside inOld
  · exact fun b hb => old.tailInside (subU hb).1
  · intro b hb c hc
    rcases Finset.mem_insert.mp hb with rfl | inOld
    · exact (subU hc).2
    · exact old.separated _ inOld _ (subU hc).1
  · exact fun s hs => decides s (Finset.mem_powerset.mpr hs)

/-- First fusion: choose an infinite set whose own tails decide every
finite test drawn from the part already selected below the cutoff. -/
theorem exists_cutoff_decisions (F : Set (Finset ℕ)) {A : Set ℕ} (infinite : A.Infinite)
    (initialDecision : Decides F ∅ A) :
    ∃ X : Set ℕ, X.Infinite ∧ X ⊆ A ∧ DecidesAtCutoffs F X := by
  classical
  let run : Run A (DecidedTests F) :=
    { start :=
        { installed := ∅
          tail := A
          prefixInside := by simp
          tailInside := Subset.rfl
          infinite := infinite
          separated := by simp
          good := by
            intro s hs
            rw [Finset.subset_empty.mp hs]
            exact initialDecision }
      empty_start := rfl
      advance := fun old => Classical.choice (deciding_successor F old) }
  refine ⟨run.result, run.result_infinite, run.result_subset_ambient, ?_⟩
  rintro a ⟨n, rfl⟩ s sIn bounded
  have installed := run.bounded_subset_prefix n sIn bounded
  exact ((run.stage (n + 1)).good s installed).of_subset (run.result_above_point_subset_tail n)

/-- Split an infinite subset of ℕ into its least point and the remainder. -/
theorem exists_least_with_tail {Y : Set ℕ} (infinite : Y.Infinite) :
    ∃ a ∈ Y, Y = insert a (Y ∩ Ioi a) := by
  classical
  let a := Nat.find infinite.nonempty
  have aIn : a ∈ Y := Nat.find_spec infinite.nonempty
  refine ⟨a, aIn, Set.Subset.antisymm ?_ (Set.insert_subset aIn inter_subset_left)⟩
  intro b hb
  by_cases eq : b = a
  · exact Or.inl eq
  · exact Or.inr ⟨hb, lt_of_le_of_ne (Nat.find_min' infinite.nonempty hb) (Ne.symm eq)⟩

/-- The points in a reservoir for which adding that point is accepted
by the fixed decision set's later tail. -/
def acceptingNext (F : Set (Finset ℕ)) (X : Set ℕ) (s : Finset ℕ) (T : Set ℕ) : Set ℕ :=
  {a ∈ T | Accepts F (insert a s) (X ∩ Ioi a)}

/-- Infinitely many accepting extensions would accept the shorter test:
take the least next point of any infinite refinement and use its acceptance. -/
theorem acceptingNext_finite_of_rejects {F : Set (Finset ℕ)} {X T : Set ℕ} {s : Finset ℕ}
    (rejected : Rejects F s T) (inside : T ⊆ X) :
    (acceptingNext F X s T).Finite := by
  classical
  by_contra notFinite
  have inf : (acceptingNext F X s T).Infinite := notFinite
  refine rejected _ inf (fun _ h => h.1) ?_
  intro Y infY YSub
  obtain ⟨a, aIn, atLeast⟩ := exists_least_with_tail infY
  have afterSub : Y ∩ Ioi a ⊆ X ∩ Ioi a :=
    fun b hb => ⟨inside (YSub hb.1).1, hb.2⟩
  have has := (YSub aIn).2 _ (infinite_above infY a) afterSub
  have same : ((↑(insert a s) : Set ℕ) ∪ (Y ∩ Ioi a)) = (s : Set ℕ) ∪ Y := by
    rw [Finset.coe_insert, Set.insert_union, ← Set.union_insert, ← atLeast]
  exact same ▸ has

private def RejectedTests (F : Set (Finset ℕ)) (installed : Finset ℕ) (tail : Set ℕ) : Prop :=
  ∀ s ⊆ installed, Rejects F s tail

private theorem rejecting_successor (F : Set (Finset ℕ)) {X : Set ℕ}
    (decides : DecidesAtCutoffs F X) (old : Stage X (RejectedTests F)) :
    Nonempty (Successor old) := by
  classical
  let bad : Set ℕ := ⋃ s ∈ (old.installed.powerset : Set (Finset ℕ)),
    acceptingNext F X s old.tail
  have badFinite : bad.Finite := old.installed.powerset.finite_toSet.biUnion fun s hs =>
    acceptingNext_finite_of_rejects (old.good s (Finset.mem_powerset.mp hs)) old.tailInside
  obtain ⟨a, aIn, aGood⟩ := (old.infinite.sdiff badFinite).nonempty
  let newTail := old.tail ∩ Ioi a
  have aInside := old.tailInside aIn
  have tailInside : newTail ⊆ X ∩ Ioi a :=
    fun b hb => ⟨old.tailInside hb.1, hb.2⟩
  refine ⟨⟨⟨insert a old.installed, newTail, ?_, ?_, infinite_above old.infinite a, ?_, ?_⟩,
    a, aIn, rfl, Subset.rfl⟩⟩
  · intro b hb
    rcases Finset.mem_insert.mp hb with rfl | inOld
    · exact aInside
    · exact old.prefixInside inOld
  · exact fun b hb => (tailInside hb).1
  · intro b hb c hc
    rcases Finset.mem_insert.mp hb with rfl | inOld
    · exact hc.2
    · exact old.separated _ inOld _ hc.1
  · intro s sub
    by_cases aInS : a ∈ s
    · let prior := s.erase a
      have priorSub : prior ⊆ old.installed := Finset.subset_insert_iff.mp sub
      have rebuild : insert a prior = s := Finset.insert_erase aInS
      have notAccept : ¬ Accepts F s (X ∩ Ioi a) := by
        intro accepts
        apply aGood
        have priorMem : prior ∈ old.installed.powerset := Finset.mem_powerset.mpr priorSub
        apply Set.mem_iUnion.mpr
        refine ⟨prior, Set.mem_iUnion.mpr ⟨priorMem, aIn, ?_⟩⟩
        rwa [rebuild]
      have sIn : (s : Set ℕ) ⊆ X := by
        intro b hb
        rcases Finset.mem_insert.mp (sub hb) with rfl | bIn
        · exact aInside
        · exact old.prefixInside bIn
      have bounded : ∀ b ∈ s, b ≤ a := by
        intro b hb
        rcases Finset.mem_insert.mp (sub hb) with rfl | bIn
        · exact le_rfl
        · exact (old.separated _ bIn _ aIn).le
      rcases decides a aInside s sIn bounded with accepts | rejects
      · exact (notAccept accepts).elim
      · exact rejects.of_subset tailInside
    · have priorSub := Finset.subset_insert_iff_of_notMem aInS |>.mp sub
      exact (old.good s priorSub).of_subset inter_subset_left

/-- Second fusion: if the empty test is rejected, select an infinite
set all of whose finite subsets remain rejected after they are installed. -/
theorem exists_no_listed_subset (F : Set (Finset ℕ)) {X : Set ℕ} (infinite : X.Infinite)
    (decides : DecidesAtCutoffs F X) (emptyRejected : Rejects F ∅ X) :
    ∃ Z : Set ℕ, Z.Infinite ∧ Z ⊆ X ∧ ∀ s ∈ F, ¬ ((s : Set ℕ) ⊆ Z) := by
  classical
  let run : Run X (RejectedTests F) :=
    { start :=
        { installed := ∅
          tail := X
          prefixInside := by simp
          tailInside := Subset.rfl
          infinite := infinite
          separated := by simp
          good := by
            intro s hs
            rw [Finset.subset_empty.mp hs]
            exact emptyRejected }
      empty_start := rfl
      advance := fun old => Classical.choice (rejecting_successor F decides old) }
  refine ⟨run.result, run.result_infinite, run.result_subset_ambient, ?_⟩
  intro s sListed sIn
  obtain ⟨n, installed⟩ := run.finite_subset_some_prefix sIn
  let st := run.stage n
  refine st.good s installed st.tail st.infinite Subset.rfl ?_
  intro Y _ ySub
  refine ⟨s, sListed, subset_union_left, ?_⟩
  intro a ha b hb notIn
  rcases hb with bIn | bIn
  · exact (notIn bIn).elim
  · exact st.separated _ (installed ha) _ (ySub bIn)

/-- Galvin's finite-prefix lemma. In the negative case the chosen set
contains no listed finite subset at all, not just no listed prefix. -/
theorem exists_homogeneous (F : Set (Finset ℕ)) {A : Set ℕ} (infinite : A.Infinite) :
    ∃ X : Set ℕ, X.Infinite ∧ X ⊆ A ∧
      ((∀ s ∈ F, ¬ ((s : Set ℕ) ⊆ X)) ∨
        (∀ Y : Set ℕ, Y.Infinite → Y ⊆ X → HasPrefix F Y)) := by
  obtain ⟨T, infT, tSub, decided⟩ := exists_deciding_thinning F ∅ infinite
  rcases decided with accepted | rejected
  · refine ⟨T, infT, tSub, Or.inr ?_⟩
    intro Y infY ySub
    simpa only [Finset.coe_empty, empty_union] using accepted Y infY ySub
  · obtain ⟨X, infX, xSub, decides⟩ := exists_cutoff_decisions F infT (Or.inr rejected)
    obtain ⟨Z, infZ, zSub, noListed⟩ := exists_no_listed_subset F infX decides (rejected.of_subset xSub)
    exact ⟨Z, infZ, zSub.trans (xSub.trans tSub), Or.inl noListed⟩

end KiwiLean.R190.Galvin
