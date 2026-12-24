import Mathlib.Data.Set.Countable
import Mathlib.Order.UpperLower.Closure
import Mathlib.Order.WellFoundedSet
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# R190 §2: the countably directed lower-set step

Lemma 1 in the manuscript. In a candidate bad sequence of lower sets,
for each ordered pair choose an element lost from the later set.
Take the upper bound of this countable row inside the earlier set.
A good pair of those bounds contradicts the corresponding omission.
For the cardinal bound, encode the complementary upper set by its
finite set of minimal generators.
-/

set_option autoImplicit false

universe u

namespace KiwiLean.R190

open Set Cardinal

/-- Countably directed in the literal manuscript sense: even for a
countable subset quantified in the ambient (possibly uncountable)
type, the common upper bound must belong to the same set. -/
def IsCountablyDirectedSet {α : Type u} [LE α] (s : Set α) : Prop :=
  ∀ B : Set α, B.Countable → B ⊆ s → ∃ x ∈ s, ∀ b ∈ B, b ≤ x

/-- Nonempty countably directed lower sets, the manuscript's D(Q). -/
structure CountablyDirectedLowerSet (α : Type u) [LE α] where
  carrier : Set α
  nonempty : carrier.Nonempty
  lower : IsLowerSet carrier
  countablyDirected : IsCountablyDirectedSet carrier

namespace CountablyDirectedLowerSet

variable {α : Type u} [Preorder α]

instance : SetLike (CountablyDirectedLowerSet α) α where
  coe := carrier
  coe_injective A B same := by cases A; cases B; congr

instance : PartialOrder (CountablyDirectedLowerSet α) :=
  PartialOrder.lift (fun A => (A : Set α)) SetLike.coe_injective

@[simp] theorem le_iff_subset {A B : CountablyDirectedLowerSet α} :
    A ≤ B ↔ (A : Set α) ⊆ (B : Set α) := Iff.rfl

/-- Principal lower sets appear among the countably directed sets. -/
def principal (a : α) : CountablyDirectedLowerSet α where
  carrier := Iic a
  nonempty := ⟨a, le_rfl⟩
  lower := isLowerSet_Iic a
  countablyDirected := fun _ _ within => ⟨a, le_rfl, within⟩

@[simp] theorem mem_principal {a x : α} : x ∈ principal a ↔ x ≤ a := Iff.rfl

@[simp] theorem principal_le_principal {a b : α} : principal a ≤ principal b ↔ a ≤ b := by
  change Iic a ⊆ Iic b ↔ a ≤ b
  exact Iic_subset_Iic

/-- The row-separation argument from Lemma 1. The only countable
objects chosen are the rows, not the ambient underlying poset. -/
theorem wellQuasiOrdered_le [WellQuasiOrderedLE α] :
    WellQuasiOrdered (fun A B : CountablyDirectedLowerSet α => A ≤ B) := by
  classical
  intro I
  by_contra! bad
  have separation (i j : ℕ) (lt : i < j) :
      ∃ x, x ∈ I i ∧ x ∉ I j :=
    Set.not_subset.mp (bad i j lt)
  choose missing belongs absent using separation
  have rowBound (i : ℕ) :
      ∃ b ∈ I i, ∀ j (lt : i < j), missing i j lt ≤ b := by
    let row := fun j : {j : ℕ // i < j} => missing i j j.2
    have countable : (Set.range row).Countable := Set.countable_range row
    have within : Set.range row ⊆ (I i : Set α) := by
      rintro _ ⟨j, rfl⟩
      exact belongs i j j.2
    obtain ⟨b, bi, bound⟩ := (I i).countablyDirected (Set.range row) countable within
    exact ⟨b, bi, fun j lt => bound _ ⟨⟨j, lt⟩, rfl⟩⟩
  choose bound inOwn aboveRow using rowBound
  obtain ⟨i, j, lt, compares⟩ := _root_.wellQuasiOrdered_le bound
  exact absent i j lt ((I j).lower ((aboveRow i j lt).trans compares) (inOwn j))

instance [WellQuasiOrderedLE α] : WellQuasiOrderedLE (CountablyDirectedLowerSet α) :=
  ⟨wellQuasiOrdered_le⟩

end CountablyDirectedLowerSet

variable {α : Type u} [PartialOrder α]

/-- This principal embedding also shows that infinite levels do not
turn finite when the lower-set construction is iterated. -/
def principalLowerSetEmbedding (α : Type u) [PartialOrder α] : α ↪o CountablyDirectedLowerSet α :=
  OrderEmbedding.ofMapLEIff CountablyDirectedLowerSet.principal
    (fun _ _ => CountablyDirectedLowerSet.principal_le_principal)

instance [Infinite α] : Infinite (CountablyDirectedLowerSet α) :=
  Infinite.of_injective (principalLowerSetEmbedding α) (principalLowerSetEmbedding α).injective

section MinimalBasis

variable [WellQuasiOrderedLE α]

private theorem minimalElements_finite (s : Set α) :
    {x : α | Minimal (· ∈ s) x}.Finite :=
  (setOfPred_minimal_antichain (· ∈ s)).finite_of_wellQuasiOrdered _root_.wellQuasiOrdered_le

/-- The actual finite collection of minimal members in a wqo poset.
Used both for Lemma 1 and for the relative trace in Lemma 2. -/
noncomputable def minimalBasis (s : Set α) : Finset α := (minimalElements_finite s).toFinset

@[simp] theorem mem_minimalBasis {s : Set α} {a : α} :
    a ∈ minimalBasis s ↔ Minimal (· ∈ s) a :=
  (minimalElements_finite s).mem_toFinset

theorem minimalBasis_subset (s : Set α) : (minimalBasis s : Set α) ⊆ s := by
  intro a ha
  exact (mem_minimalBasis.mp ha).prop

/-- A minimal generator below every point, with no closure
assumption on the original set. -/
theorem exists_minimalBasis_le {s : Set α} {a : α} (ha : a ∈ s) :
    ∃ b ∈ minimalBasis s, b ≤ a := by
  obtain ⟨b, hle, minimal⟩ := (Set.isPWO_of_wellQuasiOrderedLE s).exists_le_minimal ha
  exact ⟨b, mem_minimalBasis.mpr minimal, hle⟩

/-- For an upper set the finite basis recovers the entire set. -/
theorem mem_upperSet_iff_minimalBasis {s : Set α} (upper : IsUpperSet s) {a : α} :
    a ∈ s ↔ ∃ b ∈ minimalBasis s, b ≤ a := by
  refine ⟨exists_minimalBasis_le, ?_⟩
  rintro ⟨b, mem, le⟩
  exact upper le ((mem_minimalBasis.mp mem).prop)

/-- Encode all lower sets, not just the countably directed ones,
by the finite minimal generators of their complements. -/
noncomputable def lowerSetComplementBasis (L : LowerSet α) : Finset α :=
  minimalBasis (L : Set α)ᶜ

theorem not_mem_iff_lowerSetComplementBasis (L : LowerSet α) (x : α) :
    x ∉ L ↔ ∃ a ∈ lowerSetComplementBasis L, a ≤ x :=
  mem_upperSet_iff_minimalBasis L.lower.compl

theorem lowerSetComplementBasis_injective : Function.Injective (lowerSetComplementBasis (α := α)) := by
  intro L M same
  apply SetLike.ext
  intro x
  apply not_iff_not.mp
  rw [not_mem_iff_lowerSetComplementBasis, not_mem_iff_lowerSetComplementBasis, same]

/-- The lower-set encoding has no countability restriction; in an
infinite type, its finite subsets have the ambient cardinality. -/
theorem lowerSet_mk_le [Infinite α] : #(LowerSet α) ≤ #α :=
  (Cardinal.mk_le_of_injective lowerSetComplementBasis_injective).trans_eq
    (Cardinal.mk_finset_of_infinite α)

def countablyDirectedToLowerSet (I : CountablyDirectedLowerSet α) : LowerSet α :=
  ⟨(I : Set α), I.lower⟩

/-- The exact cardinal bound from Lemma 1. -/
theorem countablyDirectedLowerSet_mk_le [Infinite α] :
    #(CountablyDirectedLowerSet α) ≤ #α := by
  have inj : Function.Injective (countablyDirectedToLowerSet (α := α)) := by
    intro A B same
    apply SetLike.coe_injective
    exact congrArg (fun C : LowerSet α => (C : Set α)) same
  exact (Cardinal.mk_le_of_injective inj).trans lowerSet_mk_le

/-- The construction even preserves infinite cardinality exactly,
since the reverse inequality comes from principal lower sets. -/
theorem countablyDirectedLowerSet_mk_eq [Infinite α] :
    #(CountablyDirectedLowerSet α) = #α :=
  countablyDirectedLowerSet_mk_le.antisymm
    (Cardinal.mk_le_of_injective (principalLowerSetEmbedding α).injective)

end MinimalBasis
end KiwiLean.R190
