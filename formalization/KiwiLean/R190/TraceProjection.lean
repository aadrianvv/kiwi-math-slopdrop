import KiwiLean.R190.CountablyDirectedLowerSets

/-!
# R190 §3: the exact trace projection

Choose each bad finite-complement test's countable obstruction once,
not afresh for a closed family. The relative finite basis lives in the
old level, but its complement is taken in the ambient level. The
point x itself defeats any countable obstruction that closure would
have put back in the old level.
-/

set_option autoImplicit false

universe v

namespace KiwiLean.R190

open Set

section Preorder

variable {α : Type v} [Preorder α]

/-- The ambient lower set obtained by removing the upward closure of
the finite test set, including for the empty test. -/
def avoidUpperGenerators (F : Finset α) : Set α :=
  ((upperClosure (F : Set α)) : Set α)ᶜ

theorem isLowerSet_avoidUpperGenerators (F : Finset α) :
    IsLowerSet (avoidUpperGenerators F) := (UpperSet.upper _).compl

theorem mem_avoidUpperGenerators_iff {F : Finset α} {x : α} :
    x ∈ avoidUpperGenerators F ↔ ∀ a ∈ F, ¬ a ≤ x := by
  change (¬ x ∈ upperClosure (F : Set α)) ↔ _
  constructor
  · intro outside a aIn le
    exact outside (mem_upperClosure.mpr ⟨a, aIn, le⟩)
  · intro avoids inside
    obtain ⟨a, aIn, le⟩ := mem_upperClosure.mp inside
    exact avoids a aIn le

/-- The failure of countable directedness has an actual countable
witness with no bound in the ambient tested set. -/
theorem exists_countable_obstruction {s : Set α} (bad : ¬ IsCountablyDirectedSet s) :
    ∃ B : Set α, B.Countable ∧ B ⊆ s ∧ ¬ ∃ x ∈ s, ∀ b ∈ B, b ≤ x := by
  simpa only [IsCountablyDirectedSet, not_forall, not_imp, exists_prop] using bad

/-- The obstruction is fixed by the ambient finite test, independent
of which closed family is using it. The trivial branch is never used
by the nonempty non-directed closure rule. -/
noncomputable def chosenObstruction (F : Finset α) : Set α := by
  classical
  exact if bad : ¬ IsCountablyDirectedSet (avoidUpperGenerators F) then
    (exists_countable_obstruction bad).choose
  else ∅

theorem chosenObstruction_spec {F : Finset α}
    (bad : ¬ IsCountablyDirectedSet (avoidUpperGenerators F)) :
    (chosenObstruction F).Countable ∧ chosenObstruction F ⊆ avoidUpperGenerators F ∧
      ¬ ∃ x ∈ avoidUpperGenerators F, ∀ b ∈ chosenObstruction F, b ≤ x := by
  classical
  simpa only [chosenObstruction, dite_eq_left bad] using (exists_countable_obstruction bad).choose_spec

/-- A single adjacent pair of levels obeys the exact manuscript closure
rules. No requirement is placed on the empty ambient complement. -/
structure TraceClosed (old : Set α) (next : Set (CountablyDirectedLowerSet α)) : Prop where
  directed : ∀ F : Finset α, (F : Set α) ⊆ old →
    ∀ D : CountablyDirectedLowerSet α, (D : Set α) = avoidUpperGenerators F → D ∈ next
  obstruction : ∀ F : Finset α, (F : Set α) ⊆ old → (avoidUpperGenerators F).Nonempty →
    ¬ IsCountablyDirectedSet (avoidUpperGenerators F) → chosenObstruction F ⊆ old

end Preorder

section WQO

variable {α : Type v} [PartialOrder α] [WellQuasiOrderedLE α]

/-- The finite tests are chosen in the old subtype, whose upper set of
points not below x is generated there. Their lower complement is
taken in the ambient type. -/
theorem exists_finite_trace_test (old : Set α) (x : α) :
    ∃ F : Finset α, (F : Set α) ⊆ old ∧ x ∈ avoidUpperGenerators F ∧
      ∀ a ∈ old, a ∈ avoidUpperGenerators F ↔ a ≤ x := by
  classical
  let _ : WellQuasiOrderedLE old := ⟨fun seq => _root_.wellQuasiOrdered_le (fun n => (seq n : α))⟩
  let U : Set old := {a | ¬ (a : α) ≤ x}
  have upper : IsUpperSet U := by
    intro a b le aBad
    change ¬ (b : α) ≤ x
    intro bGood
    have compare : (a : α) ≤ (b : α) := le
    exact aBad (compare.trans bGood)
  let embed : old ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  let F := (minimalBasis U).map embed
  have inOld : (F : Set α) ⊆ old := by
    intro a aIn
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp aIn
    exact b.2
  have notBelow : ∀ a ∈ F, ¬ a ≤ x := by
    intro a aIn
    obtain ⟨b, basis, rfl⟩ := Finset.mem_map.mp aIn
    exact (mem_minimalBasis.mp basis).prop
  refine ⟨F, inOld, mem_avoidUpperGenerators_iff.mpr notBelow, fun a aIn => ?_⟩
  constructor
  · intro aAvoids
    by_contra notGood
    have relativeBad : (⟨a, aIn⟩ : old) ∈ U := notGood
    obtain ⟨b, basis, le⟩ := (mem_upperSet_iff_minimalBasis upper).mp relativeBad
    have bIn : (b : α) ∈ F := Finset.mem_map.mpr ⟨b, basis, rfl⟩
    exact (mem_avoidUpperGenerators_iff.mp aAvoids) b bIn le
  · intro below
    exact mem_avoidUpperGenerators_iff.mpr fun b bIn compare => notBelow b bIn (compare.trans below)

/-- Exact one-step trace projection of manuscript Lemma 2. -/
theorem TraceClosed.exists_projection {old : Set α} {next : Set (CountablyDirectedLowerSet α)}
    (closed : TraceClosed old next) (x : α) :
    ∃ D ∈ next, x ∈ D ∧ ((D : Set α) ∩ old) = Iic x ∩ old := by
  obtain ⟨F, testIn, xIn, sameTrace⟩ := exists_finite_trace_test old x
  have nonempty : (avoidUpperGenerators F).Nonempty := ⟨x, xIn⟩
  have directed : IsCountablyDirectedSet (avoidUpperGenerators F) := by
    by_contra bad
    obtain ⟨_, inAmbient, noBound⟩ := chosenObstruction_spec bad
    have inOld := closed.obstruction F testIn nonempty bad
    exact noBound ⟨x, xIn, fun a ha => (sameTrace a (inOld ha)).mp (inAmbient ha)⟩
  let D : CountablyDirectedLowerSet α :=
    ⟨avoidUpperGenerators F, nonempty, isLowerSet_avoidUpperGenerators F, directed⟩
  refine ⟨D, closed.directed F testIn D rfl, xIn, ?_⟩
  ext a
  constructor
  · rintro ⟨inside, oldMember⟩
    exact ⟨(sameTrace a oldMember).mp inside, oldMember⟩
  · rintro ⟨below, oldMember⟩
    exact ⟨(sameTrace a oldMember).mpr below, oldMember⟩

end WQO
end KiwiLean.R190
