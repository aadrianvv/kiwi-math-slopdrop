import KiwiLean.R418.PointwisePermutationClosure
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-! True supported local groups from an omega-partition. A point permutation of the
block belongs exactly when its extension fixing the full exterior comes from the
original ambient group; relative pointwise closedness is inherited, not postulated. -/
namespace KiwiLean.R418.WeightedGraphInflation
open Finset
variable {α : Type*}

abbrev incl (C : Set α) : C↪α := Function.Embedding.subtype (·∈C)

/-- The extension is the given permutation on C and the identity on the complement. -/
noncomputable def supportedGroup (G : Subgroup (Equiv.Perm α)) (C : Set α) : Subgroup (Equiv.Perm C) :=
  G.comap (Equiv.Perm.viaEmbeddingHom (incl C))

theorem supportedGroup_iff (G : Subgroup (Equiv.Perm α)) (C : Set α) (f : Equiv.Perm C) :
    f∈supportedGroup G C ↔ ∃g:G,(∀x:C,g.val x=(f x).val) ∧ ∀x∉C,g.val x=x := by
  constructor
  · intro h
    refine ⟨⟨f.viaEmbedding (incl C),h⟩,fun x=>f.viaEmbedding_apply _ x,?_⟩
    intro x hx
    exact f.viaEmbedding_apply_of_notMem _ _ (by rintro ⟨v,e⟩; exact hx (e ▸ v.property))
  · rintro ⟨g,inside,off⟩
    have e : f.viaEmbedding (incl C)=g.val := by
      ext x
      by_cases hx : x∈C
      · let y : C := ⟨x,hx⟩
        exact (f.viaEmbedding_apply (incl C) y).trans (inside y).symm
      · exact (f.viaEmbedding_apply_of_notMem _ _ (by rintro ⟨v,e⟩; exact hx (e ▸ v.property))).trans (off x hx).symm
    change f.viaEmbedding (incl C)∈G
    rw [e]; exact g.property

/-- Relative pointwise closedness descends to the group fixing the exterior of a block. -/
theorem supportedGroup_closed (G : Subgroup (Equiv.Perm α)) (C : Set α)
    (closed : finiteAgreementClosure G=G) : finiteAgreementClosure (supportedGroup G C)=supportedGroup G C := by
  classical
  apply le_antisymm _ (le_finiteAgreementClosure _)
  intro f hf
  change f.viaEmbedding (incl C)∈G
  rw [←closed]; intro S
  let A := S.preimage (incl C) (incl C).injective.injOn
  obtain ⟨k,hk,agree⟩ := hf A
  refine ⟨k.viaEmbedding (incl C),hk,?_⟩
  intro x hx
  by_cases inside : x∈C
  · let y:C := ⟨x,inside⟩
    have hy : y∈A := Finset.mem_preimage.mpr hx
    calc k.viaEmbedding (incl C) x=(k y).val := k.viaEmbedding_apply _ y
         _ = (f y).val := congrArg Subtype.val (agree y hy)
         _ = f.viaEmbedding (incl C) x := (f.viaEmbedding_apply (incl C) y).symm
  · have off : x∉Set.range (incl C) := by rintro ⟨y,e⟩; exact inside (e ▸ y.property)
    exact (k.viaEmbedding_apply_of_notMem _ _ off).trans (f.viaEmbedding_apply_of_notMem _ _ off).symm

#print axioms supportedGroup_iff
#print axioms supportedGroup_closed
end KiwiLean.R418.WeightedGraphInflation
