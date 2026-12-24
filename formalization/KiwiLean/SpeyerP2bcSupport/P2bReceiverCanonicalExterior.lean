module

public import KiwiLean.SpeyerP2bcSupport.P2bComponentRestrict

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

theorem cell_sat_active (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hAll : C (univ : Set E))
    (D : MarkSubdivision N C hAll) (j : ZeroCell N C hAll) {F : {G : Set E // C G}}
    (hF : F∈j.val.val) : alwaysSaturated (D.model j) (markedOldSet F.val) := by
  refine alwaysSaturated_of_const (D.model j) ((D.ground j).symm ▸ subset_univ _) (c:=zRank (capMarkMatroid N C cut) (markedOldSet F.val)) ?_
  intro B hB
  have K := ((marked_zero_cell_base_iff N C cut hAll j.val.val j.property
    (D.model j) (D.polytope j) B).mp hB).2 F hF
  exact (zRank_eq_zCard_of_basis K).symm

theorem receiver_canonical_exterior (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hAll : C (univ : Set E))
    (D : MarkSubdivision N C hAll) (j : ZeroCell N C hAll) (hc : cleanGround (freeMarked N)) :
    ∃ (G : {X : Set E // C X}), G∈j.val.val ∧ (∀ F∈j.val.val,G.val⊆F.val) ∧
      ∃ (T : Matroid (Option E)), T.E=(markedOldSet G.val)ᶜ ∧
        ∃ d : Disjoint ((D.model j) ↾ markedOldSet G.val).E T.E,
          D.model j=((D.model j) ↾ markedOldSet G.val).disjointSum T d := by
  obtain ⟨y,hy,hyI⟩ := j.val.property
  have yp := (cleanPolytope_intrinsic_coord _ (capMarkMatroid_ground _ _ _) hc hy none).2
  obtain ⟨G,_,hG,_⟩ := oldActiveLabels_extrema N C hAll cut y (intrinsicInterior_subset hy) yp
  let G' : {G : Set E // C G} := ⟨G,hG.1.1⟩
  have HG : G'∈j.val.val := hyI ▸ (markedActiveLabel_iff N C G' y).mpr hG.1.2
  have least (F : {G : Set E // C G}) (hF : F∈j.val.val) : G'.val⊆F.val := by
    have K := (markedActiveLabel_iff N C F y).mp (hyI.symm ▸ hF)
    exact hG.2 ⟨F.property,K⟩
  let Q := D.model j
  let T := Q ／ markedOldSet G
  have tg : T.E=(markedOldSet G)ᶜ := by
    rw [contract_ground,D.ground j,compl_eq_univ_sdiff]
  have dis : Disjoint (Q ↾ markedOldSet G).E T.E := by
    rw [restrict_ground_eq,tg]
    exact disjoint_compl_right
  exact ⟨G',HG,least,T,tg,dis,alwaysSaturated_eq_disjointSum Q (cell_sat_active N C cut hAll D j HG)⟩

theorem receiver_canonical_exterior_saturated (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hAll : C (univ : Set E))
    (D : MarkSubdivision N C hAll) (j : ZeroCell N C hAll)
    (G : {X : Set E // C X}) (hle : ∀ F∈j.val.val,G.val⊆F.val)
    (T : Matroid (Option E)) (tg : T.E=(markedOldSet G.val)ᶜ)
    (d : Disjoint ((D.model j) ↾ markedOldSet G.val).E T.E)
    (hq : D.model j=((D.model j) ↾ markedOldSet G.val).disjointSum T d)
    (F : {X : Set E // C X}) (hF : F∈j.val.val) :
    alwaysSaturated (T.comap (oldEmbed : E ↪ Option E)) (F.val)ᶜ := by
  let Q := D.model j
  let L := Q ↾ markedOldSet G.val
  let W := (markedOldSet F.val)ᶜ
  have hWt : W⊆T.E := by
    rw [tg]
    apply compl_subset_compl.mpr
    intro i hi
    cases i with
    | none => simp [markedOldSet]
    | some a => simpa [markedOldSet] using hle _ hF (by simpa [markedOldSet] using hi)
  have ws : alwaysSaturated Q W := by
    have K := alwaysSaturated_compl Q (cell_sat_active N C cut hAll D j hF)
    simpa only [Q,D.ground j,←compl_eq_univ_sdiff] using K
  have K : alwaysSaturated T W :=
    (alwaysSaturated_restrict_disjoint_right L T d W hWt).mp (hq ▸ ws)
  have f : T.E⊆range (oldEmbed : E ↪ Option E) := by
    rw [tg,marked_old_complement_image]
    exact image_subset_range _ _
  apply (saturated_comap_iff_image T oldEmbed f _).mpr
  change alwaysSaturated T (Option.some '' (F.val)ᶜ)
  rw [←marked_old_complement_image]
  exact K

#print axioms receiver_canonical_exterior
#print axioms receiver_canonical_exterior_saturated
end KiwiLean.Speyer.Structure.Penultimate
