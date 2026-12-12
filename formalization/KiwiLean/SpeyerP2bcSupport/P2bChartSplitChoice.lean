module

public import KiwiLean.SpeyerP2bcSupport.P2bChartLocalCounting
public import KiwiLean.SpeyerP2bcSupport.P2bChartSplitCounts

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure Matroid Set
open scoped Classical

theorem chart_allowed_split {n : ℕ} (M : Matroid (Fin (n+1))) (hg : M.E=univ)
    (w₁ w₂ : Fin (n+1)→ℝ) (hnl : ∀ e,M.IsNonloop e)
    (hgen : LinearIndependent ℚ (fun i=>w₁ i-w₂ i))
    (U V S X : Finset (Fin (n+1))) (hX : X⊆S)
    (h : let D := diagonalDilworth M (fun i _=>hnl i)
      RankSplit (zRank D) D.E (U : Set (Fin (n+1))) (V : Set (Fin (n+1)))) :
    tropicalAllowed M w₁ w₂ S X ↔
      tropicalAllowed (M ↾ (U : Set (Fin (n+1)))) w₁ w₂ (S∩U) (X∩U) ∧
      tropicalAllowed (M ↾ (V : Set (Fin (n+1)))) w₁ w₂ (S∩V) (X∩V) := by
  let D := diagonalDilworth M (fun i _=>hnl i)
  let A := S∩U
  let B := S∩V
  let P := tropicalAllowed M w₁ w₂ S
  let Q := tropicalAllowed (M ↾ (U : Set (Fin (n+1)))) w₁ w₂ A
  let R := tropicalAllowed (M ↾ (V : Set (Fin (n+1)))) w₁ w₂ B
  have hu : (U : Set (Fin (n+1)))⊆M.E := hg ▸ subset_univ _
  have hv : (V : Set (Fin (n+1)))⊆M.E := hg ▸ subset_univ _
  have hUV : U∪V=Finset.univ := by
    apply Finset.coe_injective
    rw [Finset.coe_union,Finset.coe_univ,h.2.2.2.1,show D.E=M.E from rfl,hg]
  have hAB : A∪B=S := by
    change (S∩U)∪(S∩V)=S
    rw [←Finset.inter_union_distrib_left,hUV,Finset.inter_univ]
  have hd : Disjoint A B := Finset.disjoint_left.mpr fun e ha hb=>
    Set.disjoint_left.mp h.2.2.1 (Finset.mem_inter.mp ha).2 (Finset.mem_inter.mp hb).2
  have ha (Y : Finset (Fin (n+1))) (hy : Y⊆S) : Y∩A=Y∩U := by
    change Y∩(S∩U)=_
    rw [←Finset.inter_assoc,Finset.inter_eq_left.mpr hy]
  have hb (Y : Finset (Fin (n+1))) (hy : Y⊆S) : Y∩B=Y∩V := by
    change Y∩(S∩V)=_
    rw [←Finset.inter_assoc,Finset.inter_eq_left.mpr hy]
  have localImp : ∀ Y⊆A∪B, P Y → Q (Y∩A) ∧ R (Y∩B) := by
    intro Y hy hY
    rw [hAB] at hy
    rw [ha Y hy,hb Y hy]
    exact ⟨tropicalAllowed_project M w₁ w₂ S U Y hu hY,
      tropicalAllowed_project M w₁ w₂ S V Y hv hY⟩
  have comp : (permitted (A∪B) P).card=(permitted A Q).card*(permitted B R).card := by
    let iPred (X : Finset (Fin (n+1))) := D.Indep (X : Set (Fin (n+1)))
    have c := rankSplit_independent_count h A B
      (Finset.coe_subset.mpr Finset.inter_subset_right)
      (Finset.coe_subset.mpr Finset.inter_subset_right)
    have ca := chart_local_count_of_subset M w₁ w₂ hnl hgen U A hu
      (by exact h.1) Finset.inter_subset_right
    have cb := chart_local_count_of_subset M w₁ w₂ hnl hgen V B hv
      (by exact h.2.1) Finset.inter_subset_right
    change (permitted (A∪B) iPred).card=(permitted A iPred).card*(permitted B iPred).card at c
    change (permitted A Q).card=(permitted A iPred).card at ca
    change (permitted B R).card=(permitted B iPred).card at cb
    rw [ca,cb,←c,hAB]
    exact chart_coloring_count_card M w₁ w₂ hnl hgen S
  change P X ↔ Q (X∩U) ∧ R (X∩V)
  rw [←ha X hX,←hb X hX]
  constructor
  · exact localImp X (hAB.symm ▸ hX)
  · intro hx
    have E := permitted_factor_of_card A B hd P Q R localImp comp
    have J : X∈permitted (A∪B) P := by
      rw [E]
      refine Finset.mem_image.mpr ⟨(X∩A,X∩B),Finset.mem_product.mpr ⟨?_,?_⟩,
        (union_split A B X (hAB.symm ▸ hX)).symm⟩
      · exact (mem_permitted _ _ _).mpr ⟨Finset.inter_subset_right,hx.1⟩
      · exact (mem_permitted _ _ _).mpr ⟨Finset.inter_subset_right,hx.2⟩
    exact ((mem_permitted _ _ _).mp J).2

#print axioms chart_allowed_split
end KiwiLean.Speyer.Structure.Cells
