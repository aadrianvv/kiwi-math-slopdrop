module

public import KiwiLean.SpeyerP2bcSupport.P2bSenderLiftMap

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

theorem alwaysSaturated_eq_disjointSum (M : Matroid E) {F : Set E} (h : alwaysSaturated M F) :
    M=(M ↾ F).disjointSum (M ／ F) (by rw [restrict_ground_eq,contract_ground]; exact disjoint_sdiff_right) := by
  let L := M ↾ F
  let R := M ／ F
  have lg : L.E=F := restrict_ground_eq
  have rg : R.E=M.E\F := contract_ground _ _
  have d : Disjoint L.E R.E := by rw [lg,rg]; exact disjoint_sdiff_right
  have pair := lift_active_minor_bases M L F h.1 (fun _ : Empty=>F) (fun e=>e.elim)
    lg (fun B=>by simp [L])
  have eg : M.E=(L.disjointSum R d).E := by
    rw [disjointSum_ground_eq,lg,rg,union_comm,sdiff_union_of_subset h.1]
  apply Matroid.ext_isBase eg
  intro B _
  constructor
  · intro hB
    exact (pair B).mpr ⟨hB,h.2 B hB,fun i=>i.elim⟩
  · exact fun hB=>((pair B).mp hB).1

omit [Fintype E] in
theorem clean_disjointSum_factor_left (L R : Matroid E) (hd : Disjoint L.E R.E)
    (h : cleanGround (L.disjointSum R hd)) : cleanGround L := by
  intro i hi
  let Q := L.disjointSum R hd
  have iQ : i∈Q.E := by rw [disjointSum_ground_eq]; exact Or.inl hi
  have H := h i iQ
  obtain ⟨B,hB,hBi⟩ := H.1.exists_mem_isBase
  have K := disjointSum_isBase_iff.mp hB
  refine ⟨K.1.indep.isNonloop_of_mem ⟨hBi,hi⟩,fun co=>H.2 ?_⟩
  apply isColoop_iff_forall_mem_isBase.mpr
  intro A hA
  exact (co.mem_of_isBase (disjointSum_isBase_iff.mp hA).1).1

omit [Fintype E] in
theorem clean_comap_of_cover {F : Type} [Fintype F] (M : Matroid E) (f : F ↪ E)
    (hf : range f=M.E) (hc : cleanGround M) :
    cleanGround (M.comap f) := by
  intro j hj
  have H := hc (f j) (hf ▸ mem_range_self j)
  refine ⟨?_,fun h=>H.2 ?_⟩
  · rw [←indep_singleton,comap_indep_iff,image_singleton,indep_singleton]
    exact ⟨H.1,f.injective.injOn⟩
  · apply isColoop_iff_forall_mem_isBase.mpr
    intro B hB
    have e : f '' (f ⁻¹' B)=B := image_preimage_eq_of_subset (hf.symm ▸ hB.subset_ground)
    have K : (M.comap f).IsBase (f ⁻¹' B) := by
      rw [comap_isBase_iff,image_preimage_eq_of_subset hf.ge,isBasis_ground_iff,e]
      exact ⟨hB,f.injective.injOn,preimage_mono hB.subset_ground⟩
    exact h.mem_of_isBase K

def receiverMarkedAppendable (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hAll : C (univ : Set E))
    (D : MarkSubdivision N C hAll) (j : ZeroCell N C hAll) (F : {G : Set E // C G}) : Prop :=
  F∈j.val.val ∧ (D.model j) ／ markedOldSet F.val =
    (capMarkMatroid N C cut) ／ markedOldSet F.val

theorem receiverMarkedAppendable_split (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hAll : C (univ : Set E))
    (D : MarkSubdivision N C hAll) (j : ZeroCell N C hAll) (F : {G : Set E // C G})
    (happ : receiverMarkedAppendable N C cut hAll D j F) :
    let Q := D.model j
    let L := Q ↾ markedOldSet F.val
    let S := capMarkMatroid N C cut
    let R := S ／ markedOldSet F.val
    let hd : Disjoint L.E R.E := by rw [restrict_ground_eq,contract_ground]; exact disjoint_sdiff_right
    Q=L.disjointSum R hd := by
  intro Q L S R hd
  have qg : Q.E=univ := D.ground j
  have s (B : Set (Option E)) (hB : Q.IsBase B) :
      S.IsBasis (B∩markedOldSet F.val) (markedOldSet F.val) :=
    ((marked_zero_cell_base_iff N C cut hAll j.val.val j.property Q (D.polytope j) B).mp hB).2 F happ.1
  obtain ⟨B,hB⟩ := Q.exists_isBase
  have sat : alwaysSaturated Q (markedOldSet F.val) :=
    alwaysSaturated_of_const Q (qg ▸ subset_univ _) (fun A hA=>(zRank_eq_zCard_of_basis (s A hA)).symm)
  have H := alwaysSaturated_eq_disjointSum Q sat
  have HE : Q ／ markedOldSet F.val=R := happ.2
  exact H.trans (disjointSum_congr_right L _ R _ hd HE)

#print axioms receiverMarkedAppendable_split
end KiwiLean.Speyer.Structure.Penultimate
