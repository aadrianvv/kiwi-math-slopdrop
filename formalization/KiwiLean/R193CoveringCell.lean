import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# R193 §3: measurable fundamental cells inside a prescribed cover

Instead of choosing nearest points and then handling ties, partition a
known half-open fundamental domain by the first indexed translate that
lands in the covering set. Move each measurable piece by that translate.
Each orbit still has exactly one representative, so the resulting
domain has the same covolume and lies in the covering set.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Pointwise

noncomputable section

namespace KiwiLean.R193CoveringCell

variable {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)

private def firstPiece (tag : L → ℕ) (D Q : Set E) (z : L) : Set E :=
  (D ∩ ((fun x : E => z +ᵥ x) ⁻¹' Q)) \
    (⋃ w : {w : L // tag w < tag z}, (fun x : E => w.val +ᵥ x) ⁻¹' Q)

private theorem mem_firstPiece {tag : L → ℕ} {D Q : Set E} {z : L} {x : E} :
    x ∈ firstPiece L tag D Q z ↔
      x ∈ D ∧ z +ᵥ x ∈ Q ∧ ∀ w : L, tag w < tag z → w +ᵥ x ∉ Q := by
  simp only [firstPiece, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion,
    not_exists, Subtype.forall, and_assoc]

private theorem exists_mem_firstPiece (tag : L → ℕ) {D Q : Set E} {x : E} (hx : x ∈ D)
    (hit : ∃ z : L, z +ᵥ x ∈ Q) : ∃ z : L, x ∈ firstPiece L tag D Q z := by
  classical
  have witnessed : ∃ i : ℕ, ∃ z : L, tag z = i ∧ z +ᵥ x ∈ Q := by
    obtain ⟨z, hz⟩ := hit
    exact ⟨tag z, z, rfl, hz⟩
  obtain ⟨z, index, hz⟩ := Nat.find_spec witnessed
  refine ⟨z, (mem_firstPiece L).mpr ⟨hx, hz, ?_⟩⟩
  intro w before hw
  have lower := Nat.find_min' witnessed ⟨w, rfl, hw⟩
  exact (not_lt_of_ge (index.trans_le lower)) before

private theorem firstPiece_unique {tag : L → ℕ} (tag_injective : Function.Injective tag)
    {D Q : Set E} {z w : L} {x : E} (hz : x ∈ firstPiece L tag D Q z)
    (hw : x ∈ firstPiece L tag D Q w) : z = w := by
  obtain ⟨_, zHits, zFirst⟩ := (mem_firstPiece L).mp hz
  obtain ⟨_, wHits, wFirst⟩ := (mem_firstPiece L).mp hw
  apply tag_injective
  exact le_antisymm (le_of_not_gt fun h => zFirst w h wHits) (le_of_not_gt fun h => wFirst z h zHits)

private theorem translate_measurable [MeasurableSpace E] [BorelSpace E] (z : L) :
    Measurable (fun x : E => z +ᵥ x) := by
  change Measurable (fun x : E => (z : E) + x)
  exact (continuous_const.add continuous_id).measurable

private theorem measurable_firstPiece [MeasurableSpace E] [BorelSpace E] [Countable L] (tag : L → ℕ) {D Q : Set E} (hD : MeasurableSet D)
    (hQ : MeasurableSet Q) (z : L) : MeasurableSet (firstPiece L tag D Q z) := by
  unfold firstPiece
  exact (hD.inter (hQ.preimage (translate_measurable L z))).diff
    (MeasurableSet.iUnion (fun w => hQ.preimage (translate_measurable L w.val)))

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DiscreteTopology L] [IsZLattice ℝ L]

/-- If translates of a measurable set by a full-rank lattice cover the
space, that set contains a measurable set meeting every lattice orbit
in exactly one point. No minimizing gauge or boundary regularity is
needed to select the representative. -/
theorem exists_measurable_cell_subset {Q : Set E} (hQ : MeasurableSet Q)
    (cover : ∀ x : E, ∃ z : L, z +ᵥ x ∈ Q) :
    ∃ F : Set E, MeasurableSet F ∧ F ⊆ Q ∧ ∀ x : E, ∃! z : L, z +ᵥ x ∈ F := by
  let b := Module.Free.chooseBasis ℤ L
  let B := b.ofZLatticeBasis ℝ L
  let D := ZSpan.fundamentalDomain B
  have spanBasis : Submodule.span ℤ (Set.range B) = L := b.ofZLatticeBasis_span ℝ
  have measurableD : MeasurableSet D := ZSpan.fundamentalDomain_measurableSet B
  have baseUnique (x : E) : ∃! z : L, z +ᵥ x ∈ D := by
    rw [← spanBasis]
    exact ZSpan.exist_unique_vadd_mem_fundamentalDomain B x
  obtain ⟨tag, injectiveTag⟩ := Countable.exists_injective_nat L
  let F : Set E := ⋃ z : L, z +ᵥ firstPiece L tag D Q z
  have measurableF : MeasurableSet F := by
    apply MeasurableSet.iUnion
    intro z
    have translation : z +ᵥ firstPiece L tag D Q z =
        (fun x : E => (-z) +ᵥ x) ⁻¹' firstPiece L tag D Q z := by
      ext x
      exact Set.mem_vadd_set_iff_neg_vadd_mem
    rw [translation]
    exact (measurable_firstPiece L tag measurableD hQ z).preimage (translate_measurable L (-z))
  have insideQ : F ⊆ Q := by
    intro y hy
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hy
    obtain ⟨x, hx, rfl⟩ := Set.mem_vadd_set.mp hz
    exact ((mem_firstPiece L).mp hx).2.1
  refine ⟨F, measurableF, insideQ, ?_⟩
  intro x
  obtain ⟨a, originIn, originUnique⟩ := baseUnique x
  obtain ⟨z, chosen⟩ := exists_mem_firstPiece L tag originIn (cover (a +ᵥ x))
  refine ⟨z + a, ?_, ?_⟩
  · change (z + a) +ᵥ x ∈ F
    rw [add_vadd]
    exact Set.mem_iUnion.mpr ⟨z, Set.mem_vadd_set.mpr ⟨a +ᵥ x, chosen, rfl⟩⟩
  · intro r hr
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hr
    have original : ((-w) + r) +ᵥ x ∈ firstPiece L tag D Q w := by
      rw [add_vadd]
      exact Set.mem_vadd_set_iff_neg_vadd_mem.mp hw
    have representative : (-w) + r = a := originUnique ((-w) + r) ((mem_firstPiece L).mp original).1
    rw [representative] at original
    have sameTag : w = z := firstPiece_unique L injectiveTag original chosen
    calc
      r = w + ((-w) + r) := by rw [← add_assoc, add_neg_cancel, zero_add]
      _ = z + a := by rw [representative, sameTag]

/-- For any additive Haar measure the selected measurable representative
set is a fundamental domain of the original full lattice. -/
theorem exists_fundamentalCell_subset (ν : Measure E) {Q : Set E} (hQ : MeasurableSet Q)
    (cover : ∀ x : E, ∃ z : L, z +ᵥ x ∈ Q) :
    ∃ F : Set E, F ⊆ Q ∧ IsAddFundamentalDomain L F ν := by
  obtain ⟨F, measurableF, inside, unique⟩ := exists_measurable_cell_subset L hQ cover
  exact ⟨F, inside, IsAddFundamentalDomain.mk' measurableF.nullMeasurableSet unique⟩

#print axioms exists_measurable_cell_subset
#print axioms exists_fundamentalCell_subset

end KiwiLean.R193CoveringCell
