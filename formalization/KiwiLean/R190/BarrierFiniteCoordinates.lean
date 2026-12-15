import KiwiLean.R190.GalvinBarrier
import Mathlib.Order.OrderIsoNat
import Mathlib.SetTheory.Ordinal.Basic

/-!
# Finite order-reflecting coordinates imply better-quasi-ordering

For a hypothetical bad barrier array, the first node and the first
node after deleting the least point must drop in some coordinate.
Each drop has a finite certificate: the initial segment containing
both the first node and the restored second node. Finitely many
applications of the Galvin lemma give a single drop coordinate on
all infinite refinements. Deleting the least point repeatedly then
gives a descending sequence in that well-order.
-/

set_option autoImplicit false

namespace KiwiLean.R190.Galvin

open Set

/-- The finite-cover form of open Ramsey. The prefix classes may
overlap: only one everywhere-valid label is needed. -/
theorem exists_homogeneous_label {ι : Type*} (labels : Finset ι)
    (F : ι → Set (Finset ℕ)) {A : Set ℕ} (infinite : A.Infinite)
    (cover : ∀ X : Set ℕ, X.Infinite → X ⊆ A → ∃ i ∈ labels, HasPrefix (F i) X) :
    ∃ X : Set ℕ, X.Infinite ∧ X ⊆ A ∧
      ∃ i ∈ labels, ∀ Y : Set ℕ, Y.Infinite → Y ⊆ X → HasPrefix (F i) Y := by
  classical
  induction labels using Finset.induction_on generalizing A with
  | empty =>
    obtain ⟨i, hi, _⟩ := cover A infinite Subset.rfl
    exact (Finset.notMem_empty i hi).elim
  | insert i labels _ ih =>
    obtain ⟨X, infX, xSub, noListed | allPositive⟩ := exists_homogeneous (F i) infinite
    · have stillCover : ∀ Y : Set ℕ, Y.Infinite → Y ⊆ X →
          ∃ j ∈ labels, HasPrefix (F j) Y := by
        intro Y infY ySub
        obtain ⟨j, jIn, has⟩ := cover Y infY (ySub.trans xSub)
        rcases Finset.mem_insert.mp jIn with rfl | inLabels
        · obtain ⟨s, sIn, initial⟩ := has
          exact (noListed s sIn (initial.1.trans ySub)).elim
        · exact ⟨j, inLabels, has⟩
      obtain ⟨Z, infZ, zSub, j, jIn, homogeneous⟩ := ih infX stillCover
      exact ⟨Z, infZ, zSub.trans xSub, j, Finset.mem_insert_of_mem jIn, homogeneous⟩
    · exact ⟨X, infX, xSub, i, Finset.mem_insert_self _ _, allPositive⟩

end KiwiLean.R190.Galvin

namespace KiwiLean.R190

open Set Galvin

private abbrev InfiniteNaturalSet := {X : Set ℕ // X.Infinite}

namespace InfiniteNaturalSet

private noncomputable def least (S : InfiniteNaturalSet) : ℕ :=
  Classical.choose (exists_least_with_tail S.2)

private theorem least_spec (S : InfiniteNaturalSet) : IsLeast S.1 S.least := by
  change IsLeast S.1 (Classical.choose (exists_least_with_tail S.2))
  obtain ⟨inside, split⟩ := Classical.choose_spec (exists_least_with_tail S.2)
  refine ⟨inside, ?_⟩
  intro b hb
  rw [split] at hb
  rcases hb with eq | high
  · rw [eq]
  · exact high.2.le

private noncomputable def dropFirst (S : InfiniteNaturalSet) : InfiniteNaturalSet :=
  ⟨S.1 ∩ Ioi S.least, infinite_above S.2 S.least⟩

private theorem dropFirst_subset (S : InfiniteNaturalSet) : S.dropFirst.1 ⊆ S.1 :=
  inter_subset_left

private noncomputable def suffixes (S : InfiniteNaturalSet) : ℕ → InfiniteNaturalSet
  | 0 => S
  | n + 1 => (suffixes S n).dropFirst

private theorem suffixes_subset (S : InfiniteNaturalSet) (n : ℕ) : (S.suffixes n).1 ⊆ S.1 := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih => exact (S.suffixes n).dropFirst_subset.trans ih

end InfiniteNaturalSet

private theorem least_of_insert_initial {X : Set ℕ} {t : Finset ℕ} {a : ℕ}
    (above : ∀ b ∈ t, a < b) (initial : InitialSegment (insert a t) X) : IsLeast X a := by
  refine ⟨initial.1 (Finset.mem_insert_self _ _), ?_⟩
  intro b hb
  by_cases included : b ∈ insert a t
  · rcases Finset.mem_insert.mp included with rfl | inTail
    · exact le_rfl
    · exact (above _ inTail).le
  · exact (initial.2 a (Finset.mem_insert_self _ _) b hb included).le

private def dropFamily {α β : Type*} [LT β] {d : ℕ} {B : Barrier}
    (f : B.Node → α) (coord : α → Fin d → β) (j : Fin d) : Set (Finset ℕ) :=
  {u | ∃ (a : ℕ) (s t : B.Node), a ∈ s.1 ∧ (∀ b ∈ t.1, a < b) ∧
    InitialSegment s.1 (u : Set ℕ) ∧ InitialSegment (insert a t.1) (u : Set ℕ) ∧
    coord (f t) j < coord (f s) j}

/-- The bad-array condition forces an open, finitely witnessed drop
in at least one coordinate on each infinite test set. -/
private theorem exists_drop_certificate {α β : Type*} [LE α] [LinearOrder β] {d : ℕ} {B : Barrier}
    (f : B.Node → α) (coord : α → Fin d → β)
    (reflects : ∀ x y, (∀ j, coord x j ≤ coord y j) → x ≤ y)
    (bad : ∀ s t : B.Node, ShiftPair s.1 t.1 → ¬ f s ≤ f t)
    (S : InfiniteNaturalSet) (inside : S.1 ⊆ B.base) :
    ∃ j ∈ (Finset.univ : Finset (Fin d)), HasPrefix (dropFamily f coord j) S.1 := by
  classical
  let s := B.firstNode S.2 inside
  let t := B.firstNode S.dropFirst.2 (S.dropFirst_subset.trans inside)
  have sInitial : InitialSegment s.1 S.1 := B.firstNode_initial _ _
  have tInitial : InitialSegment t.1 (S.1 ∩ Ioi S.least) := B.firstNode_initial _ _
  have badShift := bad s t (B.shift_of_initials S.least_spec sInitial tInitial)
  have drop : ∃ j : Fin d, coord (f t) j < coord (f s) j := by
    by_contra noDrop
    apply badShift (reflects _ _ ?_)
    exact fun j => le_of_not_gt (fun h => noDrop ⟨j, h⟩)
  obtain ⟨j, strict⟩ := drop
  have restored := tInitial.insert_least S.least_spec
  let u := s.1 ∪ insert S.least t.1
  have uInitial : InitialSegment u S.1 := sInitial.union restored
  refine ⟨j, Finset.mem_univ _, u, ?_, uInitial⟩
  exact ⟨S.least, s, t, sInitial.contains_least (B.node_nonempty s) S.least_spec,
    (fun b hb => (tInitial.1 hb).2), sInitial.restrict uInitial.1 Finset.subset_union_left,
    restored.restrict uInitial.1 Finset.subset_union_right, strict⟩

/-- An initial certificate remains valid in any infinite set with that
prefix: the first two nodes are forced by uniqueness. -/
private theorem drop_of_prefix_certificate {α β : Type*} [LT β] {d : ℕ} {B : Barrier}
    (f : B.Node → α) (coord : α → Fin d → β) (j : Fin d)
    (S : InfiniteNaturalSet) (inside : S.1 ⊆ B.base)
    (certificate : HasPrefix (dropFamily f coord j) S.1) :
    coord (f (B.firstNode S.dropFirst.2 (S.dropFirst_subset.trans inside))) j <
      coord (f (B.firstNode S.2 inside)) j := by
  obtain ⟨u, ⟨a, s, t, _, above, sFinite, tFinite, drop⟩, uInitial⟩ := certificate
  have sInitial := sFinite.trans uInitial
  have restored := tFinite.trans uInitial
  have least := least_of_insert_initial above restored
  have eq : a = S.least := le_antisymm (least.2 S.least_spec.1) (S.least_spec.2 least.1)
  subst a
  have erased : (insert S.least t.1).erase S.least = t.1 := by
    ext b
    constructor
    · intro hb
      obtain ⟨ne, bIn⟩ := Finset.mem_erase.mp hb
      exact (Finset.mem_insert.mp bIn).resolve_left ne
    · exact fun hb => Finset.mem_erase.mpr ⟨ne_of_gt (above b hb), Finset.mem_insert_of_mem hb⟩
  have tInitial := restored.erase_least S.least_spec
  rw [erased] at tInitial
  have sameS := B.nodes_eq_of_initial sInitial (B.firstNode_initial S.2 inside)
  have sameT := B.nodes_eq_of_initial tInitial
    (B.firstNode_initial S.dropFirst.2 (S.dropFirst_subset.trans inside))
  rwa [← sameS, ← sameT]

/-- A finite tuple need only reflect order; the coordinates themselves
are not assumed monotone. The codomain may be any well-ordered type. -/
theorem betterQuasiOrderedLE_of_reflects_finite_coordinates {α β : Type*}
    [Preorder α] [LinearOrder β] [WellFoundedLT β] {d : ℕ} (coord : α → Fin d → β)
    (reflects : ∀ x y, (∀ j, coord x j ≤ coord y j) → x ≤ y) : BetterQuasiOrderedLE α := by
  classical
  intro B f
  by_contra noGood
  have bad : ∀ s t : B.Node, ShiftPair s.1 t.1 → ¬ f s ≤ f t :=
    fun s t shift nondecreasing => noGood ⟨s, t, shift, nondecreasing⟩
  have cover : ∀ X : Set ℕ, X.Infinite → X ⊆ B.base →
      ∃ j ∈ (Finset.univ : Finset (Fin d)), HasPrefix (dropFamily f coord j) X :=
    fun X infinite inside => exists_drop_certificate f coord reflects bad ⟨X, infinite⟩ inside
  obtain ⟨X, infX, insideBase, j, _, homogeneous⟩ :=
    exists_homogeneous_label Finset.univ (dropFamily f coord) B.base_infinite cover
  let S : InfiniteNaturalSet := ⟨X, infX⟩
  have suffixInside (n : ℕ) : (S.suffixes n).1 ⊆ B.base :=
    (S.suffixes_subset n).trans insideBase
  let value (n : ℕ) : β :=
    coord (f (B.firstNode (S.suffixes n).2 (suffixInside n))) j
  have strictSuccessor (n : ℕ) : value (n + 1) < value n := by
    exact drop_of_prefix_certificate f coord j (S.suffixes n) (suffixInside n)
      (homogeneous _ (S.suffixes n).2 (S.suffixes_subset n))
  exact not_strictAnti_of_wellFoundedLT value (strictAnti_nat_of_succ_lt strictSuccessor)

/-- The literal ordinal-coordinate conclusion used in manuscript §6. -/
theorem betterQuasiOrderedLE_of_reflects_ordinal_coordinates {α : Type*} [Preorder α]
    {d : ℕ} (coord : α → Fin d → Ordinal)
    (reflects : ∀ x y, (∀ j, coord x j ≤ coord y j) → x ≤ y) : BetterQuasiOrderedLE α :=
  betterQuasiOrderedLE_of_reflects_finite_coordinates coord reflects

/-- Apply the preceding theorem to each inherited order on a color
fiber. The ambient carrier need not be countable. -/
theorem bqo_color_fibers_of_reflects_ordinal_coordinates {α : Type*} [Preorder α] {d : ℕ}
    (color : α → ℕ) (coord : (c : ℕ) → {x // color x = c} → Fin d → Ordinal)
    (reflects : ∀ c x y, (∀ j, coord c x j ≤ coord c y j) → x ≤ y) :
    ∀ c : ℕ, BetterQuasiOrderedLE {x // color x = c} :=
  fun c => betterQuasiOrderedLE_of_reflects_ordinal_coordinates (coord c) (reflects c)

end KiwiLean.R190
