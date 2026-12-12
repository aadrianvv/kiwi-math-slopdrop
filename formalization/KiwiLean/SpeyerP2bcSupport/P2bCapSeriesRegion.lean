module

public import KiwiLean.SpeyerP2bcSupport.P2bCapSeries
public import KiwiLean.SpeyerP2bcSupport.P2bSaturatedCuts
public import KiwiLean.SpeyerP2bcSupport.P2cTwoSeparationExact

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open KiwiLean.Speyer.Structure.Cells (zRank_eq_zCard_iff some_image_zCard)
open scoped Classical ENat

variable {E : Type}

private theorem cap_indep_full_zCard_isBase [Finite E] (M : Matroid E) {X : Set E} (hI : M.Indep X)
    (h : zCard X=zRank M M.E) : M.IsBase X := by
  apply hI.isBase_of_eRk_ge (Set.toFinite _)
  rw [hI.eRk_eq_encard]
  obtain ⟨B,hB⟩ := M.exists_isBase
  have K := h.trans (card_base_to_rank M hB).symm
  have c : X.ncard=B.ncard := by simpa only [zCard_ncard,Int.ofNat_inj] using K
  rw [←hB.encard_eq_eRank,
    ←ENat.natCast_toNat_eq_self.mpr (Set.toFinite X).encard_lt_top.ne,
    ←ENat.natCast_toNat_eq_self.mpr (Set.toFinite B).encard_lt_top.ne]
  exact_mod_cast c.symm.le

theorem capMarkMatroid_notColoop [Finite E] (N : Matroid E) (C : Set E→Prop)
    (hC : ModularCutAxioms (zRank N) C) (hG : N.E=univ) (hU : C univ) :
    ¬(capMarkMatroid N C hC).IsColoop none := by
  obtain ⟨B,hB⟩ := N.exists_isBase
  have ep : Option.some ⁻¹' (Option.some '' B)=B :=
    (Option.some_injective E).preimage_image B
  have Hi : (capMarkMatroid N C hC).Indep (Option.some '' B) := by
    apply (zRank_eq_zCard_iff _ _).mp
    rw [capMarkMatroid_rank,markedRank,ep,some_image_zCard]
    simpa using zRank_eq_zCard_of_basis hB.indep.isBasis_self
  have Hb : (capMarkMatroid N C hC).IsBase (Option.some '' B) := by
    apply cap_indep_full_zCard_isBase _ Hi
    rw [capMarkMatroid_ground,capMarkMatroid_rank,markedRank,some_image_zCard]
    rw [preimage_univ,ite_eq_right (by simp [hU]),add_zero,←hG]
    exact card_base_to_rank N hB
  intro h
  have H := h.mem_of_isBase Hb
  simp at H

theorem freeCapRegion_mem_series_polytope [Fintype E]
    (N : Matroid E) (C : Set E→Prop) (cut : ModularCutAxioms (zRank N) C)
    (x : E→ℝ) (p : ℝ) (F : Set E)
    (hg : N.E=univ) (cx : ∀ i,0≤x i) (hF : C F) (hAll : C (univ : Set E))
    (hr : ∀ U,subsetMass x U≤zRank N U) (hp : p≤1)
    (ht : subsetMass x univ+p=zRank N univ)
    (hcap : freeCapRegion (zRank N) C (subsetMass x) p F) :
    ∃ (S : Matroid (Option F)) (T : Matroid (Option (Fᶜ : Set E)))
     (hlr : (liftCapFactor F S).E ∩ (liftCapFactor Fᶜ T).E = {none})
     (hs : ¬(liftCapFactor F S).IsColoop none) (ht' : ¬(liftCapFactor Fᶜ T).IsColoop none),
      withMarkCoordinate x p∈matroidBasePolytope
        (seriesJoin (liftCapFactor F S) (liftCapFactor Fᶜ T) none hlr hs ht') := by
  classical
  let L := N.comap (Subtype.val : F→E)
  let Q := (N ／ F).comap (Subtype.val : (Fᶜ : Set E)→E)
  let S := capMarkMatroid L (fun X=>C (Subtype.val '' X)) (cutOnSubtype_modular N C cut F)
  let T := capMarkMatroid Q (spansRankCut Q) (spansRankCut_modular Q)
  have lG : L.E=univ := by simp [L,hg]
  have qG : Q.E=univ := by
    ext i
    simp [Q,hg]
  have lU : C (Subtype.val '' (univ : Set F)) := by simpa using hF
  have sG : S.E=univ := capMarkMatroid_ground _ _ _
  have tG : T.E=univ := capMarkMatroid_ground _ _ _
  have sN : ¬S.IsColoop none := capMarkMatroid_notColoop _ _ _ lG lU
  have tN : ¬T.IsColoop none := capMarkMatroid_notColoop _ _ _ qG rfl
  have H : withMarkCoordinate x p ∈ convexHull ℝ (eligibleCapVertices F S T) :=
    freeCapRegion_mem_clipped_hull N C cut x p F hg cx hF hAll hr hp ht hcap
  rw [eligibleCapVertices_eq_series_vertices F S T sG tG sN tN] at H
  exact ⟨S,T,_,_,_,H⟩

#print axioms freeCapRegion_mem_series_polytope
end KiwiLean.Speyer.Structure.Penultimate
