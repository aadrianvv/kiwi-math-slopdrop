module

public import KiwiLean.SpeyerP2bcSupport.ModularCutRank

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical
variable {E : Type*} [Finite E]

theorem matroid_zRank_finite_axioms (M : Matroid E) : FiniteRankAxioms (zRank M) :=
  ⟨by simp [zRank],zRank_mono M,zRank_submod M,fun X => by
    exact Int.ofNat_le.mpr (ENat.toNat_le_toNat (M.eRk_le_encard X) (finite_encard X))⟩

noncomputable def cutOldRank (M : Matroid E) (H : Set E) : Set H → ℤ :=
  zRank (M.comap (Subtype.val : H → E))

noncomputable def cutIsFull (M : Matroid E) (B H : Set E) (X : Set H) : Prop :=
  FullLoss M B H (Subtype.val '' X)

omit [Finite E] in
theorem cutOldRank_eq (M : Matroid E) (H : Set E) (X : Set H) :
    cutOldRank M H X = zRank M (Subtype.val '' X) := by
  simp [cutOldRank,zRank,eRk_comap]

theorem cutIsFull_modular (M : Matroid E) (B H : Set E) :
    ModularCutAxioms (cutOldRank M H) (cutIsFull M B H) := by
  constructor
  · intro X Y h hX
    have H₁ : Subtype.val '' Y ⊆ H := by rintro _ ⟨i,_,rfl⟩; exact i.property
    have H₂ := rankLoss_mono M B (Set.image_mono h : Subtype.val '' X ⊆ Subtype.val '' Y)
    exact ⟨H₁,le_antisymm (rankLoss_mono M B H₁) (hX.2 ▸ H₂)⟩
  · intro X Y h hR hY
    have H₁ : Subtype.val '' X ⊆ H := by rintro _ ⟨i,_,rfl⟩; exact i.property
    have H₂ := rankLoss_mono M B H₁
    have K := zRank_mono M
      (union_subset_union_left B (Set.image_mono h : Subtype.val '' X ⊆ Subtype.val '' Y))
    have R := hY.2
    rw [cutOldRank_eq,cutOldRank_eq] at hR
    unfold rankLoss at H₂ R
    refine ⟨H₁,?_⟩
    unfold rankLoss
    omega
  · intro X Y hX hY hmod
    simp only [cutOldRank_eq,Set.image_inter Subtype.val_injective,Set.image_union] at hmod
    unfold cutIsFull
    rw [Set.image_inter Subtype.val_injective]
    exact fullLoss_inter_of_modular M B H hX hY hmod

noncomputable def fullLossMarkedMatroid (M : Matroid E) (B H : Set E) : Matroid (Option H) :=
  ((cutIsFull_modular M B H).markedRank_axioms
    (matroid_zRank_finite_axioms (M.comap (Subtype.val : H → E)))).matroid

theorem fullLossMarkedMatroid_rank (M : Matroid E) (B H : Set E) (A : Set (Option H)) :
    zRank (fullLossMarkedMatroid M B H) A =
      zRank M (Subtype.val '' (Option.some ⁻¹' A)) +
      if none∈A ∧ ¬ FullLoss M B H (Subtype.val '' (Option.some ⁻¹' A)) then 1 else 0 := by
  rw [fullLossMarkedMatroid,FiniteRankAxioms.matroid_rank,markedRank]
  simp only [zRank,eRk_comap,cutIsFull]
  by_cases ha : none ∈ A <;> by_cases hc : FullLoss M B H (Subtype.val '' (Option.some ⁻¹' A)) <;> simp [ha,hc]

omit [Finite E] in
theorem oldSubset_image_some {H : Set E} (X : Set H) :
    Option.some ⁻¹' (Option.some '' X) = X :=
  Function.Injective.preimage_image (fun _ _ h => Option.some.inj h) X

theorem markedOld_rank (M : Matroid E) (B H : Set E) (X : Set H) :
    zRank (fullLossMarkedMatroid M B H) (Option.some '' X) = zRank M (Subtype.val '' X) := by
  rw [fullLossMarkedMatroid_rank,oldSubset_image_some]
  simp

theorem markedWithNew_rank (M : Matroid E) (B H : Set E) (X : Set H) :
    zRank (fullLossMarkedMatroid M B H) (insert none (Option.some '' X)) =
      zRank M (Subtype.val '' X) + if FullLoss M B H (Subtype.val '' X) then 0 else 1 := by
  have P : Option.some ⁻¹' (insert none (Option.some '' X)) = X := by
    ext i
    simp
  rw [fullLossMarkedMatroid_rank,P]
  by_cases h : FullLoss M B H (Subtype.val '' X) <;> simp [h]

theorem markedWithNew_rank_eq_iff (M : Matroid E) (B H : Set E) (X : Set H) :
    zRank (fullLossMarkedMatroid M B H) (insert none (Option.some '' X)) =
      zRank (fullLossMarkedMatroid M B H) (Option.some '' X) ↔
        FullLoss M B H (Subtype.val '' X) := by
  rw [markedWithNew_rank,markedOld_rank]
  by_cases h : FullLoss M B H (Subtype.val '' X) <;> simp [h]

theorem markedExtension_rank_preserving (M : Matroid E) (B H : Set E) :
    zRank (fullLossMarkedMatroid M B H) univ = zRank M H := by
  have U : (univ : Set (Option H)) = insert none (Option.some '' (univ : Set H)) := by
    ext x; cases x <;> simp
  have E : Subtype.val '' (univ : Set H) = H := by ext i; simp
  rw [U,markedWithNew_rank,E]
  simp [FullLoss]

#print axioms markedWithNew_rank_eq_iff
#print axioms markedExtension_rank_preserving
end KiwiLean.Speyer.Structure.Penultimate
