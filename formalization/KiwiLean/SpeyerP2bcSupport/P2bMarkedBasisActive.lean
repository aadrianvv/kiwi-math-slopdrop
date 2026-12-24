module

public import KiwiLean.SpeyerP2bcSupport.P2bBasisActiveCut
public import KiwiLean.SpeyerP2bcSupport.BasePacking

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Set Matroid
open scoped Classical BigOperators

variable {E : Type*} [Finite E]

noncomputable def someBasisScore {H : Set E} (U : Set (Option H)) (F : Set H) : ℤ :=
   zCard ((Option.some ⁻¹' U)∩F)

noncomputable def markedBasisScore {H : Set E} (U : Set (Option H)) : ℤ :=
   if none∈U then 1 else 0

theorem someBasisScore_modular {H : Set E} (U : Set (Option H)) (F G : Set H) :
    someBasisScore U F+someBasisScore U G=someBasisScore U (F∩G)+someBasisScore U (F∪G) := by
  have K := ncard_union_add_ncard_inter ((Option.some ⁻¹' U)∩F) ((Option.some ⁻¹' U)∩G)
  have Q : ((Option.some ⁻¹' U)∩F)∩((Option.some ⁻¹' U)∩G) = (Option.some ⁻¹' U)∩(F∩G) := by
    ext x; simp only [mem_inter_iff]; tauto
  rw [←inter_union_distrib_left,Q] at K
  unfold someBasisScore
  change (((_ : Set H).ncard:ℤ)+((_ : Set H).ncard:ℤ)) =
    (((_ : Set H).ncard:ℤ)+((_ : Set H).ncard:ℤ))
  omega

theorem markedBasisScore_eq_card {H : Set E} (U : Set (Option H)) (F : Set H) :
    zCard (U∩insert none (Option.some '' F)) = someBasisScore U F+markedBasisScore U := by
  have he : U ∩ insert none (Option.some '' F) =
      (Option.some '' ((Option.some ⁻¹' U)∩F)) ∪ (U∩{none}) := by
    ext x;cases x <;> simp
  have hd : Disjoint (Option.some '' ((Option.some ⁻¹' U)∩F)) (U∩{none}) := by
    apply disjoint_left.mpr
    rintro x ⟨i,_,rfl⟩ ⟨_,h⟩
    simp at h
  have Ccard := ncard_image_of_injective ((Option.some ⁻¹' U)∩F) (@Option.some_injective H)
  have hc : zCard (Option.some '' ((Option.some ⁻¹' U)∩F)) = someBasisScore U F := by
    change (((Option.some '' ((Option.some ⁻¹' U)∩F)).ncard:ℤ)) = (((_ : Set H).ncard:ℤ))
    rw [Ccard]
  rw [he,zCard_union hd,hc]
  congr 1
  unfold markedBasisScore
  by_cases hn : none∈U
  · rw [inter_eq_right.mpr (singleton_subset_iff.mpr hn),ite_eq_left hn]
    simp [zCard]
  · have hh : U∩{none}=∅ := by simp [hn]
    simp [hh,hn,zCard]

theorem markedSpecializedBasisOld_feasible (M : Matroid E) (B H : Set E)
    {U : Set (Option H)} (hU : (fullLossMarkedMatroid M B H).IsBase U) (F : Set H) :
    someBasisScore U F≤cutOldRank M H F := by
  have C : Option.some '' ((Option.some ⁻¹' U)∩F) ⊆ U ∩ Option.some '' F := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨hi.1,mem_image_of_mem _ hi.2⟩
  have hI := hU.indep.subset (C.trans inter_subset_left)
  have R := indep_card_le_rank hI (C.trans inter_subset_right)
  rw [markedOld_rank,←cutOldRank_eq] at R
  change (((Option.some '' ((Option.some ⁻¹' U)∩F)).ncard:ℤ)) ≤ _ at R
  rw [ncard_image_of_injective _ (@Option.some_injective H)] at R
  exact R

theorem markedSpecializedBasisCut_feasible (M : Matroid E) (B H : Set E)
    {U : Set (Option H)} (hU : (fullLossMarkedMatroid M B H).IsBase U) {F : Set H}
    (hF : cutIsFull M B H F) :
    someBasisScore U F+markedBasisScore U≤cutOldRank M H F := by
  have R := indep_card_le_rank (hU.indep.inter_right (insert none (Option.some '' F)))
    (inter_subset_right : U∩insert none (Option.some '' F)⊆insert none (Option.some '' F))
  rw [markedBasisScore_eq_card,markedWithNew_rank,ite_eq_left (show FullLoss M B H (Subtype.val '' F) from hF),add_zero,
    ←cutOldRank_eq] at R
  exact R

def markedCellActive (M : Matroid E) (B H : Set E) (cell : Matroid (Option H)) (F : Set H) : Prop :=
  BasisActiveCut (cutOldRank M H) (cutIsFull M B H)
    (fun (U : {U // cell.IsBase U}) X=>someBasisScore U.val X)
    (fun U : {U // cell.IsBase U}=>markedBasisScore U.val) F

set_option maxHeartbeats 600000 in
theorem markedCellActive_closed (M : Matroid E) (B H : Set E) (cell : Matroid (Option H))
    (hbase : ∀ U, cell.IsBase U → (fullLossMarkedMatroid M B H).IsBase U)
    (hclean : cleanGround cell) (hg : cell.E=univ) {F G : Set H}
    (hF : markedCellActive M B H cell F) (hG : markedCellActive M B H cell G) :
    markedCellActive M B H cell (F∩G) ∧ markedCellActive M B H cell (F∪G) ∧
      cutOldRank M H F+cutOldRank M H G = cutOldRank M H (F∩G)+cutOldRank M H (F∪G) := by

  let A := {U : Set (Option H) // cell.IsBase U}
  let x (b : A) (X : Set H) := someBasisScore b.val X
  let p (b : A) := markedBasisScore b.val
  have K : ∃ U, cell.IsBase U ∧ none∉U := by
    by_contra! h
    exact (hclean none (hg ▸ mem_univ _)).2
      (isColoop_iff_forall_mem_isBase.mpr fun U hU => h U hU)
  obtain ⟨U,hU,hUn⟩ := K
  let b₀ : A := ⟨U,hU⟩
  have hb₀ : p b₀=0 := by simp [p,b₀,markedBasisScore,hUn]
  have hmod (b : A) (X Y : Set H) :
      x b X+x b Y=x b (X∩Y)+x b (X∪Y) := someBasisScore_modular b.val X Y
  have hfeas (X : Set H) : x b₀ X≤cutOldRank M H X :=
    markedSpecializedBasisOld_feasible M B H (hbase U hU) X
  have hcut (b : A) (X : Set H) (hX : cutIsFull M B H X) : x b X+p b≤cutOldRank M H X :=
    markedSpecializedBasisCut_feasible M B H (hbase b.val b.property) hX
  exact basis_active_cut_closed (A:=A) (cutOldRank M H) (cutIsFull M B H)
    (zRank_submod (M.comap (Subtype.val : H → E))) (cutIsFull_modular M B H) x p
    b₀ hb₀ hmod hfeas hcut hF hG

set_option maxHeartbeats 600000 in
theorem markedCellActive_flat (M : Matroid E) (B H : Set E) (hHE : H⊆M.E)
    (cell : Matroid (Option H))
    (hbase : ∀ U, cell.IsBase U → (fullLossMarkedMatroid M B H).IsBase U)
    (hclean : cleanGround cell) (hg : cell.E=univ) {F : Set H}
    (hF : markedCellActive M B H cell F) :
    (M.comap (Subtype.val : H → E)).IsFlat F := by
  let N := M.comap (Subtype.val : H → E)
  have g : N.E=univ := by
    ext x; simp [N,hHE x.property]
  let T (U : {U // cell.IsBase U}) : Set H := Option.some ⁻¹' U.val
  let p (U : {U // cell.IsBase U}) : ℤ := markedBasisScore U.val
  change N.IsFlat F
  apply basis_active_isFlat N (cutIsFull M B H) T p
  · intro U X hX
    exact markedSpecializedBasisCut_feasible M B H (hbase U.val U.property) hX
  · intro X hX
    apply (cutIsFull_modular M B H).up _ hX
    exact N.subset_closure _ (g.symm ▸ subset_univ X)
  · intro i _
    have hi : Option.some i ∈ cell.E := hg ▸ mem_univ _
    obtain ⟨U,hU,hiU⟩ := (hclean _ hi).1.exists_mem_isBase
    exact ⟨⟨U,hU⟩,hiU⟩
  · exact g.symm ▸ subset_univ F
    -- The cut label agrees with the basis-count formulation.
  · exact hF


#print axioms markedCellActive_closed
#print axioms markedCellActive_flat
end KiwiLean.Speyer.Structure.Penultimate
