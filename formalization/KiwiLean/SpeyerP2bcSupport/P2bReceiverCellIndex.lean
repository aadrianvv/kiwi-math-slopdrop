module

public import KiwiLean.SpeyerP2bcSupport.P2bZeroOnlyTopSum
public import KiwiLean.SpeyerP2bcSupport.P2bSenderOccupationExact

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

noncomputable def cutCellAmbient (N : Matroid E) : Set (Option E→ℝ) :=
  matroidBasePolytope (freeMarked N)

noncomputable def cutCellLabels (N : Matroid E) (C : Set E→Prop) :
    {G : Set E // C G}→HyperCut (Option E→ℝ) := fun G=>freeMarkedHyperCut N G.val

abbrev ZeroCell (N : Matroid E) (C : Set E→Prop) (hAll : C (univ : Set E)) :=
  {A : signedActiveLabels (cutCellAmbient N) (cutCellLabels N C) //
    (⟨univ,hAll⟩ : {G : Set E // C G})∈A.val}

instance cutCellFinite (N : Matroid E) (C : Set E→Prop) :
    Finite (signedActiveLabels (cutCellAmbient N) (cutCellLabels N C)) := by
  unfold signedActiveLabels
  infer_instance

instance zeroCellFinite (N : Matroid E) (C : Set E→Prop) (hAll : C (univ : Set E)) :
    Finite (ZeroCell N C hAll) := by
  change Finite {A : signedActiveLabels (cutCellAmbient N) (cutCellLabels N C) //
    (⟨univ,hAll⟩ : {G : Set E // C G})∈A.val}
  infer_instance

noncomputable def zeroCellClosed (N : Matroid E) (C : Set E→Prop) (hAll : C (univ : Set E))
    (i : ZeroCell N C hAll) : Set (Option E→ℝ) :=
  closedActiveFace (cutCellAmbient N) (cutCellLabels N C) i.val.val

theorem zeroCells_sum (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hg : N.E=univ) (hAll : C (univ : Set E))
    (h0 : ¬C ∅) (hN : ∀ i,N.IsNonloop i) (hpos : 0<zRank N univ)
    (hsize : 2≤Fintype.card (Option E)) :
    let _ := Fintype.ofFinite (ZeroCell N C hAll)
    ∃ Q : ZeroCell N C hAll→Matroid (Option E),
      (∀ i,(Q i).E=univ ∧ cleanGround (Q i) ∧ matroidBasePolytope (Q i)=zeroCellClosed N C hAll i) ∧
        rankTop (freeMarked N)=∑ i,rankTop (Q i) := by
  intro inst
  let : Fintype (ZeroCell N C hAll) := inst
  obtain ⟨Q,hQ,_,eq⟩ :=
    freeMarked_rankTop_zeroInterface_sum N C cut hg hAll h0 hN hpos hsize
  let I := signedActiveLabels (cutCellAmbient N) (cutCellLabels N C)
  let : Fintype I := @Fintype.ofFinite I (cutCellFinite N C)
  let a₀ : {G : Set E // C G} := ⟨univ,hAll⟩
  let y (i : ZeroCell N C hAll) := Q i.val
  refine ⟨y,fun i=>hQ i.val,?_⟩
  change rankTop (freeMarked N)=∑ i : ZeroCell N C hAll,rankTop (Q i.val)
  change rankTop (freeMarked N)=∑ i∈(Finset.univ : Finset I).filter (fun i=>a₀∈i.val),rankTop (Q i) at eq
  refine eq.trans ?_
  exact Finset.sum_bij (fun i hi=>⟨i,(Finset.mem_filter.mp hi).2⟩)
    (fun _ _=>Finset.mem_univ _)
    (fun _ _ _ _ h=>congrArg Subtype.val h)
    (fun i _=>⟨i.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.property⟩,rfl⟩)
    (fun _ _=>rfl)

theorem zeroCell_index_injective (N : Matroid E) (C : Set E→Prop) (hAll : C (univ : Set E)) :
    Function.Injective (zeroCellClosed N C hAll) := by
  intro i j h
  let P := cutCellAmbient N
  let L := cutCellLabels N C
  have Pconv : Convex ℝ P := convex_convexHull ℝ _
  have Pclosed : IsClosed P := by
    have H : (matroidBaseVertices (freeMarked N)).Finite := (Set.finite_range baseVector).subset
      (fun z hz=>by obtain ⟨B,hB,e⟩ := hz; exact ⟨B,e⟩)
    exact H.isCompact_convexHull (𝕜 := ℝ) |>.isClosed
  have e := strictActiveFace_is_intrinsicInterior P Pconv Pclosed L
    ⟨_,i.property⟩ i.val.property
  have f := strictActiveFace_is_intrinsicInterior P Pconv Pclosed L
    ⟨_,j.property⟩ j.val.property
  change closedActiveFace P L i.val.val=closedActiveFace P L j.val.val at h
  obtain ⟨x,hi,hx⟩ := i.val.property
  have K : x∈strictActiveFace P L i.val.val := ⟨hi,hx⟩
  have H : x∈strictActiveFace P L j.val.val := by rw [←f,←h,e]; exact K
  exact Subtype.ext (Subtype.ext (hx.symm.trans H.2))

#print axioms zeroCells_sum
#print axioms zeroCell_index_injective
end KiwiLean.Speyer.Structure.Penultimate
