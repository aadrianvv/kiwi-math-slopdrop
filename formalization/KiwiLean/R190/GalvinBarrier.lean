import KiwiLean.R190.GalvinOpenRamsey
import Mathlib.Data.Finset.Max

/-!
# The barrier and shift in R190, §6

An initial segment is finite, but its support may be an arbitrary
set of natural numbers. For a genuine barrier the initial segment
of an infinite set is unique. Removing its least point yields a
*proper* initial segment of the node from the next tail.
-/

set_option autoImplicit false

namespace KiwiLean.R190.Galvin

open Set

theorem InitialSegment.restrict {s : Finset ℕ} {X Y : Set ℕ}
    (initial : InitialSegment s X) (inside : Y ⊆ X) (keep : (s : Set ℕ) ⊆ Y) :
    InitialSegment s Y :=
  ⟨keep, fun a ha b hb hbs => initial.2 a ha b (inside hb) hbs⟩

theorem InitialSegment.trans {s t : Finset ℕ} {X : Set ℕ}
    (first : InitialSegment s (t : Set ℕ)) (second : InitialSegment t X) :
    InitialSegment s X := by
  refine ⟨first.1.trans second.1, ?_⟩
  intro a ha b hb bNot
  by_cases bIn : b ∈ t
  · exact first.2 a ha b bIn bNot
  · exact second.2 a (first.1 ha) b hb bIn

theorem InitialSegment.comparable {s t : Finset ℕ} {X : Set ℕ}
    (first : InitialSegment s X) (second : InitialSegment t X) :
    s ⊆ t ∨ t ⊆ s := by
  classical
  by_cases sub : s ⊆ t
  · exact Or.inl sub
  · right
    have witness : ∃ a ∈ s, a ∉ t := by
      by_contra noWitness
      apply sub
      intro a ha
      by_contra absent
      exact noWitness ⟨a, ha, absent⟩
    obtain ⟨a, as, atNot⟩ := witness
    intro b bt
    by_contra bsNot
    exact (not_lt_of_ge (second.2 b bt a (first.1 as) atNot).le)
      (first.2 a as b (second.1 bt) bsNot)

theorem InitialSegment.union {s t : Finset ℕ} {X : Set ℕ}
    (first : InitialSegment s X) (second : InitialSegment t X) :
    InitialSegment (s ∪ t) X := by
  refine ⟨?_, ?_⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with hs | ht
    · exact first.1 hs
    · exact second.1 ht
  · intro a ha b hb bNot
    rcases Finset.mem_union.mp ha with hs | ht
    · exact first.2 a hs b hb (fun h => bNot (Finset.mem_union_left _ h))
    · exact second.2 a ht b hb (fun h => bNot (Finset.mem_union_right _ h))

theorem InitialSegment.contains_least {s : Finset ℕ} {X : Set ℕ} {a : ℕ}
    (initial : InitialSegment s X) (nonempty : s.Nonempty) (least : IsLeast X a) : a ∈ s := by
  by_contra absent
  obtain ⟨b, hb⟩ := nonempty
  exact (not_lt_of_ge (least.2 (initial.1 hb))) (initial.2 b hb a least.1 absent)

theorem InitialSegment.erase_least {s : Finset ℕ} {X : Set ℕ} {a : ℕ}
    (initial : InitialSegment s X) (least : IsLeast X a) :
    InitialSegment (s.erase a) (X ∩ Ioi a) := by
  refine ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨ne, inS⟩ := Finset.mem_erase.mp hb
    exact ⟨initial.1 inS, lt_of_le_of_ne (least.2 (initial.1 inS)) ne.symm⟩
  · intro b hb c hc absent
    exact initial.2 b (Finset.mem_erase.mp hb).2 c hc.1
      (fun h => absent (Finset.mem_erase.mpr ⟨ne_of_gt hc.2, h⟩))

theorem InitialSegment.insert_least {t : Finset ℕ} {X : Set ℕ} {a : ℕ}
    (initial : InitialSegment t (X ∩ Ioi a)) (least : IsLeast X a) :
    InitialSegment (insert a t) X := by
  refine ⟨?_, ?_⟩
  · intro b hb
    rcases Finset.mem_insert.mp hb with rfl | inT
    · exact least.1
    · exact (initial.1 inT).1
  · intro b hb c hc absent
    have cNe : c ≠ a := fun h => absent (h ▸ Finset.mem_insert_self a t)
    have inTail : c ∈ X ∩ Ioi a := ⟨hc, lt_of_le_of_ne (least.2 hc) cNe.symm⟩
    rcases Finset.mem_insert.mp hb with rfl | inT
    · exact inTail.2
    · exact initial.2 b inT c inTail (fun h => absent (Finset.mem_insert_of_mem h))

end KiwiLean.R190.Galvin

namespace KiwiLean.R190

open Set Galvin

/-- An infinite inclusion antichain whose nodes meet all infinite
subsets of their union by an initial segment. -/
structure Barrier where
  nodes : Set (Finset ℕ)
  infinite : nodes.Infinite
  antichain : ∀ ⦃s t⦄, s ∈ nodes → t ∈ nodes → s ⊆ t → s = t
  meets : ∀ X : Set ℕ, X.Infinite → X ⊆ {n | ∃ s ∈ nodes, n ∈ s} →
    ∃ s ∈ nodes, InitialSegment s X

/-- The least point of the first node strictly precedes the second
node, and removing it leaves a proper initial segment of the second
node (ABDP, Definition 4.4). -/
def ShiftPair (s t : Finset ℕ) : Prop :=
  ∃ a ∈ s, (∀ b ∈ s, a ≤ b) ∧ (∀ b ∈ t, a < b) ∧
    InitialSegment (s.erase a) (t : Set ℕ) ∧ s.erase a ≠ t

/-- The witness-based shift is exactly the two conditions on the
least points of nonempty nodes in ABDP, Definition 4.4. -/
theorem shiftPair_iff_min {s t : Finset ℕ} (hs : s.Nonempty) (ht : t.Nonempty) :
    ShiftPair s t ↔ s.min' hs < t.min' ht ∧
      InitialSegment (s.erase (s.min' hs)) (t : Set ℕ) ∧ s.erase (s.min' hs) ≠ t := by
  constructor
  · rintro ⟨a, aIn, least, above, initial, proper⟩
    have eq : a = s.min' hs :=
      le_antisymm (least _ (Finset.min'_mem _ _)) (Finset.min'_le _ _ aIn)
    subst a
    exact ⟨above _ (Finset.min'_mem _ _), initial, proper⟩
  · rintro ⟨strict, initial, proper⟩
    exact ⟨s.min' hs, Finset.min'_mem _ _, fun b hb => Finset.min'_le _ _ hb,
      fun b hb => strict.trans_le (Finset.min'_le _ _ hb), initial, proper⟩

/-- Better-quasi-ordering in the arbitrary-barrier definition. -/
def BetterQuasiOrderedLE (α : Type*) [LE α] : Prop :=
  ∀ (B : Barrier) (f : {s // s ∈ B.nodes} → α),
    ∃ s t, ShiftPair s.1 t.1 ∧ f s ≤ f t

namespace Barrier

def base (B : Barrier) : Set ℕ := {n | ∃ s ∈ B.nodes, n ∈ s}

abbrev Node (B : Barrier) := {s // s ∈ B.nodes}

theorem base_infinite (B : Barrier) : B.base.Infinite := by
  classical
  intro finite
  refine B.infinite (finite.toFinset.powerset.finite_toSet.subset ?_)
  intro s hs
  exact Finset.mem_powerset.mpr (fun b hb => finite.mem_toFinset.mpr ⟨s, hs, hb⟩)

theorem node_nonempty (B : Barrier) (s : B.Node) : s.1.Nonempty := by
  classical
  by_contra nonempty
  have empty : s.1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
  have emptyNode : (∅ : Finset ℕ) ∈ B.nodes := empty ▸ s.2
  refine B.infinite ((Set.finite_singleton (∅ : Finset ℕ)).subset ?_)
  intro t ht
  exact Set.mem_singleton_iff.mpr (B.antichain emptyNode ht (Finset.empty_subset _)).symm

theorem nodes_eq_of_initial (B : Barrier) {X : Set ℕ} {s t : B.Node}
    (first : InitialSegment s.1 X) (second : InitialSegment t.1 X) : s = t := by
  apply Subtype.ext
  rcases first.comparable second with sub | sub
  · exact B.antichain s.2 t.2 sub
  · exact (B.antichain t.2 s.2 sub).symm

noncomputable def firstNode (B : Barrier) {X : Set ℕ}
    (infinite : X.Infinite) (inside : X ⊆ B.base) : B.Node :=
  ⟨Classical.choose (B.meets X infinite inside), (Classical.choose_spec (B.meets X infinite inside)).1⟩

theorem firstNode_initial (B : Barrier) {X : Set ℕ}
    (infinite : X.Infinite) (inside : X ⊆ B.base) :
    InitialSegment (B.firstNode infinite inside).1 X :=
  (Classical.choose_spec (B.meets X infinite inside)).2

theorem shift_of_initials (B : Barrier) {X : Set ℕ} {a : ℕ} (least : IsLeast X a)
    {s t : B.Node} (first : InitialSegment s.1 X) (next : InitialSegment t.1 (X ∩ Ioi a)) :
    ShiftPair s.1 t.1 := by
  have aIn := first.contains_least (B.node_nonempty s) least
  have aNot : a ∉ t.1 := fun h => lt_irrefl a (next.1 h).2
  have notReverse : ¬ (t.1 ⊆ s.1) := by
    intro sub
    exact aNot (B.antichain t.2 s.2 sub ▸ aIn)
  have erased := first.erase_least least
  have forward : s.1.erase a ⊆ t.1 :=
    (erased.comparable next).resolve_right (fun sub => notReverse (sub.trans (Finset.erase_subset _ _)))
  refine ⟨a, aIn, (fun b hb => least.2 (first.1 hb)), (fun b hb => (next.1 hb).2), erased.restrict next.1
    (Finset.coe_subset.mpr forward), ?_⟩
  intro equal
  apply notReverse
  rw [← equal]
  exact Finset.erase_subset _ _

end Barrier
end KiwiLean.R190
