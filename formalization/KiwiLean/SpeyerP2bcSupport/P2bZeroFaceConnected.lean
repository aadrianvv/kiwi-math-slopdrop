module

public import KiwiLean.SpeyerP2bcSupport.P2bInteriorRankStrict

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

theorem marked_zero_face_left_connected (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hg : N.E=univ) (hAll : C (univ : Set E))
    (hN : ∀ i,N.IsNonloop i)
    (A : Set {G : Set E // C G}) (hA : (⟨univ,hAll⟩ : {G : Set E // C G})∈A)
    (F : {G : Set E // C G}) (hF : F∈A) (hle : ∀ G∈A,F.val⊆G.val)
    (Q : Matroid (Option E))
    (x : Option E→ℝ) (hx : x∈intrinsicInterior ℝ (matroidBasePolytope (freeMarked N)))
    (hxQ : x∈matroidBasePolytope Q)
    (hQ : matroidBasePolytope Q=closedActiveFace (matroidBasePolytope (freeMarked N))
      (fun G : {G : Set E // C G}=>freeMarkedHyperCut N G.val) A) :
    CircuitConnected ((capMarkMatroid N C cut) ↾ markedOldSet F.val) := by
  classical
  let S := capMarkMatroid N C cut
  let X := markedOldSet F.val
  let M := S ↾ X
  change CircuitConnected M
  apply (rankConnected_iff_circuitConnected M).mp
  intro D H split
  have e : M.E=X := restrict_ground_eq
  have mem0 : none∈M.E := e ▸ mem_insert _ _
  have splitOld (D H : Set (Option E)) (hs : RankSplit (zRank M) M.E D H) (h0 : none∉D) : False := by
    have dX : D⊆X := by rw [←e,←hs.2.2.2.1]; exact subset_union_left
    have im : Option.some '' (Option.some ⁻¹' D)=D := by
      ext t
      cases t <;> simp [h0]
    have ep : none∉D := h0
    have eqR : zRank M D=zRank (freeMarked N) D := by
      have E' : zRank M D=zRank S D := by
        unfold M zRank
        rw [restrict_eRk_eq _ dX]
      rw [E',capMarkMatroid_rank,freeMarked,capMarkMatroid_rank,markedRank,markedRank]
      simp [ep]
    have hgT : (freeMarked N).E=univ := capMarkMatroid_ground _ _ _
    have dT : D⊆(freeMarked N).E := hgT ▸ subset_univ _
    have hnT : ((freeMarked N).E\D).Nonempty := ⟨none,hgT ▸ mem_univ _,h0⟩
    have Hs := connected_basePolytope_intrinsic_rank_strict (freeMarked N)
      (freeMarked_connected_of_loopless N hg hN) hx dT hs.1 hnT
    have Hmass : subsetMass x D=zRank M D := by
      apply basePolytope_mass_const_of_bases Q hxQ D
      intro B hB
      have W := (marked_zero_cell_least_basis N C cut hAll A hA F hF hle Q hQ B).mp hB
      have R : M.IsBase (B∩X) := W.1
      rw [rankSplit_eq_disjointSum hs] at R
      have hb := (disjointSum_isBase_iff.mp R).1
      have eb : (B∩X)∩(M ↾ D).E=B∩D := by
        rw [restrict_ground_eq]
        ext j
        have h := @dX j
        simp only [mem_inter_iff]
        tauto
      rw [eb] at hb
      exact (zRank_eq_zCard_of_basis ((isBase_restrict_iff (e ▸ dX)).mp hb)).symm
    rw [Hmass,eqR] at Hs
    exact (lt_irrefl _) Hs
  by_cases h : none∈D
  · have H0 : none∉H := (Set.disjoint_left.mp split.2.2.1 h)
    exact splitOld H D (rankSplit_swap split) H0
  · exact splitOld D H split h

theorem marked_zero_face_exterior_positive_defect (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hg : N.E=univ) (hN : ∀ i,N.IsNonloop i)
    (F D : Set E) (hD : D.Nonempty) (R : Matroid (Option E))
    (dis : Disjoint ((capMarkMatroid N C cut) ↾ markedOldSet F).E R.E)
    {x : Option E→ℝ} (hx : x∈intrinsicInterior ℝ (matroidBasePolytope (freeMarked N)))
    (hxQ : x∈matroidBasePolytope (((capMarkMatroid N C cut) ↾ markedOldSet F).disjointSum R dis))
    (hDg : Option.some '' D⊆R.E)
    (hs : ∀ B,R.IsBase B → R.IsBasis (B∩Option.some '' D) (Option.some '' D)) :
    zRank R (Option.some '' D)<zRank N D := by
  let T := freeMarked N
  let Q := ((capMarkMatroid N C cut) ↾ markedOldSet F).disjointSum R dis
  have g : T.E=univ := capMarkMatroid_ground _ _ _
  have s : Option.some '' D⊆T.E := g ▸ subset_univ _
  have k : (T.E\Option.some '' D).Nonempty := ⟨none,g ▸ mem_univ _,by simp⟩
  have h := connected_basePolytope_intrinsic_rank_strict T
    (freeMarked_connected_of_loopless N hg hN) hx s (hD.image Option.some) k
  have hm : subsetMass x (Option.some '' D)=zRank R (Option.some '' D) := by
    apply basePolytope_mass_const_of_bases Q hxQ
    intro B hB
    have H := (disjointSum_isBase_iff.mp hB).2.1
    have K := zRank_eq_zCard_of_basis (hs _ H)
    rw [inter_assoc,inter_eq_right.mpr hDg] at K
    exact K.symm
  have hr : zRank T (Option.some '' D)=zRank N D := by
    change zRank (capMarkMatroid N (spansRankCut N) (spansRankCut_modular N)) (Option.some '' D)=_
    rw [capMarkMatroid_rank,markedRank,
      (Option.some_injective E).preimage_image D]
    simp
  rw [hm,hr] at h
  exact_mod_cast h

#print axioms marked_zero_face_exterior_positive_defect
#print axioms marked_zero_face_left_connected
end KiwiLean.Speyer.Structure.Penultimate
