module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverExteriorChart

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

theorem saturated_contract_complement_restrict (Q : Matroid E) {V : Set E}
    (hV : alwaysSaturated Q V) : Q ／ (Q.E \ V)=Q ↾ V := by
  have K := alwaysSaturated_contract_restrict Q hV (alwaysSaturated_full Q) hV.1
  rwa [restrict_ground_eq_self] at K

theorem receiverMarkedAppendable_iff_exterior (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (ng : N.E=univ) (hAll : C (univ : Set E))
    (D : MarkSubdivision N C hAll) (j : ZeroCell N C hAll)
    (y : Option E→ℝ) (hyI : activeLabels (cutCellLabels N C) y=j.val.val)
    (L T : Matroid (Option E)) (d : Disjoint L.E T.E)
    (hq : D.model j=L.disjointSum T d) (f : E ↪ Option E) (hf : f=oldEmbed)
    (hr : T.E⊆range f) (W : Set E) (hW : alwaysSaturated (T.comap f) W) :
    receiverAppendable N (T.comap f) C y W ↔
      ∃ (F : {G : Set E // C G}), F.val=Wᶜ ∧ receiverMarkedAppendable N C cut hAll D j F := by
  let Q := D.model j
  let V := f '' W
  let R := T.comap f
  have vT : V⊆T.E := fun _ h=>((saturated_comap_iff_image T f hr W).mp hW).1 h
  have vs : alwaysSaturated Q V := by
    change alwaysSaturated (D.model j) V
    rw [hq]
    exact (alwaysSaturated_restrict_disjoint_right L T d V vT).mpr
      ((saturated_comap_iff_image T f hr W).mp hW)
  have qc : Q.E=univ := D.ground j
  have eqQ : Q ／ Vᶜ=T ↾ V := by
    have H := saturated_contract_complement_restrict Q vs
    rw [qc,←compl_eq_univ_sdiff] at H
    rw [H]
    change (D.model j) ↾ V=T ↾ V
    rw [hq]
    apply Matroid.ext_indep
    · simp [restrict_ground_eq]
    · intro I _
      rw [restrict_indep_iff,restrict_indep_iff,disjointSum_indep_iff]
      constructor
      · intro h
        exact ⟨by simpa only [inter_eq_left.mpr (h.2.trans vT)] using h.1.2.1,h.2⟩
      · intro h
        have k : I∩L.E=∅ := Set.disjoint_iff_inter_eq_empty.mp (d.symm.mono_left (h.2.trans vT))
        exact ⟨⟨by rw [k]; exact L.empty_indep,
          by simpa only [inter_eq_left.mpr (h.2.trans vT)] using h.1, h.2.trans (vT.trans subset_union_right)⟩,h.2⟩
  have mark (F : Set E) (hF : F=Wᶜ) : markedOldSet F=Vᶜ := by
    subst F
    rw [←compl_compl (markedOldSet (Wᶜ)),marked_old_complement_image,compl_compl]
    change (Option.some '' W)ᶜ = (f '' W)ᶜ
    rw [hf]
    rfl
  have eqiff (F : {G : Set E // C G}) (hF : F.val=Wᶜ) :
      Q ／ markedOldSet F.val=(capMarkMatroid N C cut) ／ markedOldSet F.val ↔
      N ／ F.val=R ↾ W := by
    rw [marked_contract_eq_oldMap N C cut ng F.property,mark F.val hF,eqQ]
    constructor
    · intro e
      rw [restrict_comap_eq,e]
      rw [hf]
      exact (comap_map (oldEmbed : E ↪ Option E).injective).symm
    · intro e
      rw [restrict_comap_eq] at e
      rw [←hf,e]
      apply (map_comap _ f.injective.injOn).symm
      rw [restrict_ground_eq]
      exact image_subset_range _ _
  have act (F : {G : Set E // C G}) :
      F∈j.val.val ↔ F.val∈oldActiveLabels N C y := by
    rw [←hyI]
    exact (markedActiveLabel_iff N C F y).trans
      ⟨fun h=>⟨F.property,h⟩,fun h=>h.2⟩
  rw [receiverAppendable,ng,←compl_eq_univ_sdiff]
  constructor
  · intro h
    let F : {G : Set E // C G} := ⟨Wᶜ,h.2.2.1.1⟩
    exact ⟨F,rfl,(act F).mpr h.2.2.1,(eqiff F rfl).mpr h.2.2.2⟩
  · rintro ⟨F,hF,h⟩
    refine ⟨subset_univ _,hW,?_,?_⟩
    · exact hF ▸ (act F).mp h.1
    · exact hF ▸ (eqiff F hF).mp h.2

theorem receiverMarkedAppendable_boolean {J : Type} [Fintype J]
    (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (ng : N.E=univ) (hAll : C (univ : Set E))
    (D : MarkSubdivision N C hAll) (j : ZeroCell N C hAll)
    (L T : Matroid (Option E)) (d : Disjoint L.E T.E)
    (hq : D.model j=L.disjointSum T d)
    (hr : T.E⊆range (oldEmbed : E ↪ Option E))
    (hp : cleanGround (freeMarked N))
    (block : J→Set E) (hb : ∀ i,alwaysSaturated (T.comap (oldEmbed : E ↪ Option E)) (block i)) :
    ∃ tmax : Finset J, ∀ t : Finset J,
      (∃ (F : {G : Set E // C G}), F.val=(terminalUnion block t)ᶜ ∧
        receiverMarkedAppendable N C cut hAll D j F) ↔ t⊆tmax := by
  obtain ⟨y,hy,hyI⟩ := j.val.property
  have yQ : y∈matroidBasePolytope (D.model j) := by
    rw [D.polytope j]
    exact ⟨intrinsicInterior_subset hy,hyI.symm ▸ subset_rfl⟩
  have yT : y∈matroidBasePolytope (L.disjointSum T d) := hq ▸ yQ
  have y0 := (cleanPolytope_intrinsic_coord _ (capMarkMatroid_ground _ _ _) hp hy none).2
  have yP : y∈matroidBasePolytope (freeMarked N) := intrinsicInterior_subset hy
  have hA : (univ : Set E)∈oldActiveLabels N C y := by
    refine ⟨hAll,(markedActiveLabel_iff N C ⟨univ,hAll⟩ y).mp ?_⟩
    change (⟨univ,hAll⟩ : {G : Set E // C G})∈activeLabels (cutCellLabels N C) y
    rw [hyI]
    exact j.property
  rw [←ng] at hA
  let R := T.comap (oldEmbed : E ↪ Option E)
  have mass (X : Set E) (hX : alwaysSaturated R X) :
      subsetMass (fun i=>y (some i)) X=zRank R X :=
    exteriorChart_mass L T d yT oldEmbed hr X hX
  obtain ⟨s,hs⟩ := receiver_appendable_boolean N R C cut hAll y yP y0 hA mass block hb
  refine ⟨s,fun t=>?_⟩
  exact (receiverMarkedAppendable_iff_exterior N C cut ng hAll D j y hyI L T d hq
    oldEmbed rfl hr _ (terminalUnion_saturated R block hb t)).symm.trans (hs t)

#print axioms receiverMarkedAppendable_iff_exterior
#print axioms receiverMarkedAppendable_boolean
end KiwiLean.Speyer.Structure.Penultimate
