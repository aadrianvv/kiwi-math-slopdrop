module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverSenderBackward
public import KiwiLean.SpeyerP2bcSupport.P2bReserveChartTransport

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

theorem sender_recover_interior (N : Matroid E) (F : Set E)
    (Q L R : Matroid (Option E)) (hL : L.E=markedOldSet F) (hd : Disjoint L.E R.E)
    (decomp : Q=L.disjointSum R hd)
    (conn : CircuitConnected (freeMarked N))
    {y : Option E→ℝ} (hy : y∈intrinsicInterior ℝ (matroidBasePolytope (freeMarked N)))
    (yQ : y∈matroidBasePolytope Q)
    (clean : cleanGround (L.comap (markSubtypeMap F)))
    (sub : matroidBasePolytope (L.comap (markSubtypeMap F)) ⊆
      matroidBasePolytope (freeMarked (N.comap (Subtype.val : F→E))))
    {x : Option F→ℝ} (hx : x∈intrinsicInterior ℝ (matroidBasePolytope (L.comap (markSubtypeMap F)))) :
    x∈intrinsicInterior ℝ (matroidBasePolytope (freeMarked (N.comap (Subtype.val : F→E)))) := by
  let f := markSubtypeMap F
  let L' := L.comap f
  let N' := N.comap (Subtype.val : F→E)
  let T := freeMarked N
  let T' := freeMarked N'
  have tg : T.E=univ := capMarkMatroid_ground _ _ _
  have t'g : T'.E=univ := capMarkMatroid_ground _ _ _
  have fR : range f=L.E := (markSubtypeMap_range F).trans hL.symm
  have lg : L'.E=univ := by rw [comap_ground_eq,←fR,preimage_range]
  have fk := markSubtypeMap_injective F
  apply interior_weak_matroid_rank_criterion T' L' t'g lg sub hx
  intro D hDn hDp hSat
  have tr : zRank L' L'.E=zRank T' T'.E := by
    obtain ⟨B,hB⟩ := L'.exists_isBase
    have H := baseVector_mem_polytope_iff.mp (sub (baseVector_mem_polytope_iff.mpr hB))
    exact (card_base_to_rank L' hB).symm.trans (card_base_to_rank T' H)
  let U := Option.some ⁻¹' D
  by_cases h : none∈D ∧ spansRankCut N' U
  · have H : zRank T' D=zRank T' T'.E := by
      change zRank (capMarkMatroid N' (spansRankCut N') _) D = zRank (capMarkMatroid N' (spansRankCut N') _) T'.E
      rw [t'g,capMarkMatroid_rank,capMarkMatroid_rank,markedRank,markedRank,preimage_univ]
      have S : zRank N' (Option.some ⁻¹' D)=zRank N' univ := h.2
      simp [spansRankCut,h.1,S]
    rw [H,←tr]
    exact clean_saturated_proper_rank_lt L' clean (lg.symm ▸ (subset_univ D).ssubset_of_ne hDp) hSat
  · have Part : f '' D⊂T.E := by
      rw [tg]
      refine (subset_univ _).ssubset_of_ne ?_
      intro h'
      apply hDp
      apply Set.eq_univ_of_forall
      intro i
      obtain ⟨j,hj,e⟩ := (h'.symm ▸ mem_univ (f i) : f i∈f '' D)
      exact fk e ▸ hj
    have Rq : zRank Q (f '' D)=zRank L' D := by
      have hI : f '' D⊆L.E := fR ▸ image_subset_range _ _
      have H := congrArg (fun M : Matroid (Option E)=>zRank M (f '' D))
        (restrict_disjointSum_left_explicit L R hd)
      have K : zRank Q (f '' D)=zRank L (f '' D) := by
        rw [decomp]
        simpa [zRank,restrict_eRk_eq _ hI] using H
      exact K.trans (by simp [L',zRank])
    have satQ (B : Set (Option E)) (hB : Q.IsBase B) :
        Q.IsBasis (B∩f '' D) (f '' D) := by
      have hbase := (disjointSum_isBase_iff.mp (decomp ▸ hB)).1
      have P : L'.IsBase (f ⁻¹' (B∩L.E)) := by
        rw [comap_isBase_iff,image_preimage_eq_of_subset fR.ge,isBasis_ground_iff]
        have e : f '' (f ⁻¹' (B∩L.E))=B∩L.E :=
          image_preimage_eq_of_subset (fR.symm ▸ inter_subset_right)
        exact ⟨e.symm ▸ hbase,fk.injOn,preimage_mono inter_subset_right⟩
      have hL' := hSat _ P
      have J := (comap_isBasis_iff.mp hL').1
      rw [Set.image_inter fk,image_preimage_eq_of_subset (fR.symm ▸ inter_subset_right)] at J
      have E' : (B∩L.E)∩(f '' D)=B∩(f '' D) := by
        have hI : f '' D⊆L.E := fR ▸ image_subset_range _ _
        rw [inter_assoc, inter_eq_right.mpr hI]
      rw [E'] at J
      have qR : Q ↾ L.E=L := by
        rw [decomp]; exact restrict_disjointSum_left_explicit L R hd
      exact J.of_isRestriction (qR ▸ restrict_isRestriction Q L.E (by
        rw [decomp,disjointSum_ground_eq]; exact subset_union_left))
    have R' : zRank T (f '' D)=zRank T' D := by
      change zRank (freeMarked N) (f '' D)=zRank (freeMarked N') D
      rw [freeMarked,freeMarked,capMarkMatroid_rank,capMarkMatroid_rank,markedRank,markedRank,
        (markSubtypeMap_preimages F D).1,(markSubtypeMap_preimages F D).2]
      have eq : zRank N (Subtype.val '' U)=zRank N' U := by simp [N',zRank]
      change zRank N (Subtype.val '' U)+(if none∈D ∧ ¬spansRankCut N (Subtype.val '' U) then 1 else 0) =
        zRank N' U+(if none∈D ∧ ¬spansRankCut N' U then 1 else 0)
      rw [eq]
      by_cases noneD : none∈D
      · have ns : ¬spansRankCut N' U := fun h'=>h ⟨noneD,h'⟩
        have ns0 : ¬spansRankCut N (Subtype.val '' U) := by
          intro H
          have r : zRank N' univ=zRank N F := by
            simp only [N',zRank,eRk_comap,mark_subtype_image_univ]
          have h1 := zRank_mono N' (subset_univ U)
          have h2 := zRank_mono N (subset_univ F)
          have H' : zRank N (Subtype.val '' U)=zRank N univ := H
          have p : zRank N' U=zRank N' univ := by omega
          exact ns p
        simp [noneD,ns,ns0]
      · simp [noneD]
    have hn : (f '' D).Nonempty := hDn.image f
    have hc : (T.E\(f '' D)).Nonempty := by
      obtain ⟨i,hi,hn⟩ := Set.exists_of_ssubset Part
      exact ⟨i,hi,hn⟩
    have H := interior_cell_constant_rank_defect T Q conn hy yQ Part.subset hn hc satQ
    rwa [Rq,R'] at H

#print axioms sender_recover_interior
end KiwiLean.Speyer.Structure.Penultimate
