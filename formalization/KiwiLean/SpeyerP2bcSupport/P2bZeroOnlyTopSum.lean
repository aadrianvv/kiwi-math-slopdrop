module

public import KiwiLean.SpeyerP2bcSupport.P2bPositiveFaceSeries
public import KiwiLean.SpeyerP2bcSupport.P2bFreeMarkedTopSum

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

theorem freeMarked_rankTop_zeroInterface_sum (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hg : N.E=univ) (hAll : C (univ : Set E))
    (h0 : ¬C ∅) (hN : ∀ i,N.IsNonloop i) (hpos : 0<zRank N univ)
    (hsize : 2≤Fintype.card (Option E)) :
    let P := matroidBasePolytope (freeMarked N)
    let L := fun F : {G : Set E // C G} => freeMarkedHyperCut N F.val
    let I := signedActiveLabels P L
    let finiteI : Finite I := by dsimp [I,signedActiveLabels]; infer_instance
    let inst : Fintype I := Fintype.ofFinite I
    ∃ Q : I→Matroid (Option E),
      (∀ i, (Q i).E=univ ∧ cleanGround (Q i) ∧ matroidBasePolytope (Q i)=closedActiveFace P L i.val) ∧
      (∀ i, (⟨univ,hAll⟩ : {F : Set E // C F})∉i.val → Cells.rankTop (Q i)=0) ∧
      Cells.rankTop (freeMarked N)=∑ i∈Finset.univ.filter (fun i : I => (⟨univ,hAll⟩ : {F : Set E // C F})∈i.val),
        Cells.rankTop (Q i) := by
  classical
  let T := freeMarked N
  let P := matroidBasePolytope T
  let L := fun F : {G : Set E // C G} => freeMarkedHyperCut N F.val
  let I := signedActiveLabels P L
  let finite : Finite I := by dsimp [I,signedActiveLabels,L]; infer_instance
  let inst : Fintype I := Fintype.ofFinite I
  let a₀ : {F : Set E // C F} := ⟨univ,hAll⟩
  change ∃ Q : I→Matroid (Option E),
      (∀ i, (Q i).E=univ ∧ cleanGround (Q i) ∧ matroidBasePolytope (Q i)=closedActiveFace P L i.val) ∧
      (∀ i, a₀∉i.val → Cells.rankTop (Q i)=0) ∧
      Cells.rankTop T=∑ i∈Finset.univ.filter (fun i : I => a₀∈i.val), Cells.rankTop (Q i)
  obtain ⟨Q,hQ,_,eq⟩ := freeMarked_rankTop_interior_sum N C cut hg hAll hN hpos hsize
  have cz : cleanGround T := freeMarked_clean_of_loopless N hg hN hpos
  have kill (i : I) (hi : a₀∉i.val) : Cells.rankTop (Q i)=0 := by
    obtain ⟨y,hy,hyI⟩ := i.property
    have yP : y∈P := intrinsicInterior_subset hy
    have yp := (cleanPolytope_intrinsic_coord T (capMarkMatroid_ground _ _ _) cz hy none).2
    obtain ⟨F,U,hF,_⟩ := oldActiveLabels_extrema N C hAll cut y yP yp
    let F' : {G : Set E // C G} := ⟨F,hF.1.1⟩
    have HF : F'∈i.val := hyI ▸ (markedActiveLabel_iff N C F' y).mpr hF.1.2
    have least (G : {G : Set E // C G}) (hG : G∈i.val) : F'.val⊆G.val := by
      have J := (markedActiveLabel_iff N C G y).mp (hyI.symm ▸ hG)
      exact hF.2 ⟨G.property,J⟩
    have yQ : y∈matroidBasePolytope (Q i) := by
      rw [(hQ i).2.2]
      exact ⟨yP,hyI.symm ▸ subset_rfl⟩
    have y0 := freeMarked_zero_label_value N yP
    have pos : 0<capValue (zRank N) (subsetMass (fun j=>y (some j))) (y none) F := by
      by_contra hn
      have K := (hF.1.2 univ hAll).trans (le_of_not_gt hn)
      have V : a₀∈activeLabels L y := (markedActiveLabel_iff N C a₀ y).mpr
        (fun G hG=>(hF.1.2 G hG).trans (le_of_not_gt hn) |>.trans_eq y0.symm)
      exact hi (hyI ▸ V)
    exact marked_positive_cell_rankTop_zero N C cut hg hAll h0 i.val F' HF least (Q i)
      (hQ i).1 (hQ i).2.1 (hQ i).2.2 yQ pos
  refine ⟨Q,hQ,kill,?_⟩
  rw [eq,Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _=>by by_cases hi : a₀∈i.val <;> simp [hi,kill]

#print axioms freeMarked_rankTop_zeroInterface_sum
end KiwiLean.Speyer.Structure.Penultimate
