module

public import KiwiLean.SpeyerP2bcSupport.P2bCapFactorLabels

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

theorem marked_active_cell_series_model (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hg : N.E=univ) (hAll : C (univ : Set E))
    (A : Set {G : Set E // C G}) (F : {G : Set E // C G}) (hF : F∈A)
    (hle : ∀ G∈A,F.val⊆G.val)
    (Q : Matroid (Option E)) (qG : Q.E=univ) (cq : cleanGround Q)
    (hQ : matroidBasePolytope Q=closedActiveFace (matroidBasePolytope (freeMarked N))
      (fun G : {G : Set E // C G}=>freeMarkedHyperCut N G.val) A) :
    let L := liftCapFactor F.val (capLeft N C cut F.val)
    let R := liftCapFactor F.valᶜ (capRight N F.val)
    ∃ (R' : Matroid (Option E)) (e : L.E∩R'.E={none})
      (hl : ¬L.IsColoop none) (hr : ¬R'.IsColoop none),
      Q=seriesJoin L R' none e hl hr ∧ R'.E=R.E ∧
        ∀ B, R'.IsBase B → R.IsBase B := by
  classical
  let L₀ := capLeft N C cut F.val
  let R₀ := capRight N F.val
  let L := liftCapFactor F.val L₀
  let R := liftCapFactor F.valᶜ R₀
  change ∃ (R' : Matroid (Option E)) (e : L.E∩R'.E={none})
      (hl : ¬L.IsColoop none) (hr : ¬R'.IsColoop none),
      Q=seriesJoin L R' none e hl hr ∧ R'.E=R.E ∧
        ∀ B, R'.IsBase B → R.IsBase B
  have lg : L₀.E=univ := capLeft_ground N C cut F.val
  have rg : R₀.E=univ := capRight_ground N F.val
  have interL : L.E∩R.E={none} := liftCapFactor_disjointExceptMark F.val L₀ R₀ lg rg
  let W := (N ／ F.val).comap (Subtype.val : (F.valᶜ : Set E)→E)
  have wl : (N.comap (Subtype.val : F.val→E)).E=univ := by simp [hg]
  have wr : W.E=univ := by ext i; simp [W,hg]
  have lU : C (Subtype.val '' (univ : Set F.val)) := by simpa using F.property
  have nl : ¬L₀.IsColoop none := capMarkMatroid_notColoop _ _ _ wl lU
  have nr : ¬R₀.IsColoop none := capMarkMatroid_notColoop W (spansRankCut W) (spansRankCut_modular W) wr rfl
  have nL : ¬L.IsColoop none := liftCapFactor_notColoop _ _ nl
  have nR : ¬R.IsColoop none := liftCapFactor_notColoop _ _ nr
  let S := seriesJoin L R none interL nL nR
  have gg : L.E∪R.E=univ := by
    rw [liftCapFactor_ground _ _ lg,liftCapFactor_ground _ _ rg]
    ext i
    cases i <;> simp [em]
  have he : matroidBasePolytope S=markedCapHull N C cut F.val := by
    change convexHull ℝ (matroidBaseVertices S)=convexHull ℝ (eligibleCapVertices F.val L₀ R₀)
    rw [eligibleCapVertices_eq_series_vertices F.val L₀ R₀ lg rg nl nr]
  let I : Fintype A := Fintype.ofFinite _
  let X (G : A) := Option.some '' (G.val.val\F.val)
  have hgR : R.E=insert none (Option.some '' (F.valᶜ : Set E)) := liftCapFactor_ground _ _ rg
  have hX (G : A) : X G⊆R.E\{none} := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨hgR ▸ mem_insert_of_mem _ (mem_image_of_mem _ hi.2),by simp⟩
  have hB (B : Set (Option E)) : Q.IsBase B ↔ S.IsBase B ∧ ∀ G : A,R.IsBasis (B∩X G) (X G) := by
    constructor
    · intro h
      have hb := baseVector_mem_polytope_iff.mpr h
      rw [hQ] at hb
      have ht : baseVector B ∈matroidBasePolytope S := by
        rw [he,←marked_singleton_cap_eq_hull N C cut hg hAll F]
        exact ⟨hb.1,singleton_subset_iff.mpr (hb.2 hF)⟩
      have hB' := baseVector_mem_polytope_iff.mp ht
      refine ⟨hB',fun G=>?_⟩
      have Factive := (markedActiveLabel_iff N C F _).mp (hb.2 hF)
      have Gactive := (markedActiveLabel_iff N C G.val _).mp (hb.2 G.property)
      have crd := (cap_nested_active_iff_saturates N C hg (hle G.val G.property)
        G.val.property ⟨F.property,Factive⟩).mp ⟨G.val.property,Gactive⟩
      obtain ⟨U,V,hU,hV,_,rfl⟩ := (seriesJoin_base L R none interL nL nR B).mp hB'
      have e : (U∪V)∩X G=V∩X G := by
        ext i
        have J (a : i∈U) (b : i∈X G) : False := by
          have K : i∈L.E∩R.E := ⟨hU.subset_ground a,(hX G b).1⟩
          rw [interL] at K
          exact (hX G b).2 K
        simp only [mem_union,mem_inter_iff]
        tauto
      rw [e]
      have cg : V∩X G⊆X G := inter_subset_right
      exact basis_of_indep_card_eq (hV.indep.inter_right _) cg ((hX G).trans sdiff_subset)
        (e ▸ crd)
    · rintro ⟨hB',hs⟩
      have H := baseVector_mem_polytope_iff.mpr hB'
      rw [he,←marked_singleton_cap_eq_hull N C cut hg hAll F] at H
      have Factive := (markedActiveLabel_iff N C F _).mp (singleton_subset_iff.mp H.2)
      apply baseVector_mem_polytope_iff.mp
      rw [hQ]
      refine ⟨H.1,fun G hG=>?_⟩
      have Gactive := (cap_nested_active_iff_saturates N C hg (hle G hG) G.property ⟨F.property,Factive⟩).mpr
        (zRank_eq_zCard_of_basis (hs ⟨G,hG⟩)).symm
      exact (markedActiveLabel_iff N C G _).mpr Gactive.2
  obtain ⟨R',p',h',eq,eg,bases⟩ := seriesJoin_saturated_face L R none interL nL nR Q (qG.trans gg.symm)
    (cq none (qG ▸ mem_univ _)).2 X hX hB
  exact ⟨R',p',nL,h',eq,eg,fun D hD=>((bases D).mp hD).1⟩

theorem marked_positive_cell_rankTop_zero (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hg : N.E=univ) (hAll : C (univ : Set E))
    (h0 : ¬C ∅) (A : Set {G : Set E // C G}) (F : {G : Set E // C G}) (hF : F∈A)
    (hle : ∀ G∈A,F.val⊆G.val)
    (Q : Matroid (Option E)) (qG : Q.E=univ) (cq : cleanGround Q)
    (hQ : matroidBasePolytope Q=closedActiveFace (matroidBasePolytope (freeMarked N))
      (fun G : {G : Set E // C G}=>freeMarkedHyperCut N G.val) A)
    {x : Option E→ℝ} (hx : x∈matroidBasePolytope Q)
    (hpos : 0<capValue (zRank N) (subsetMass (fun i=>x (some i))) (x none) F.val) :
    Cells.rankTop Q=0 := by
  classical
  obtain ⟨R',interL,nL,nR,eq,hgR,old⟩ :=
    marked_active_cell_series_model N C cut hg hAll A F hF hle Q qG cq hQ
  let L := liftCapFactor F.val (capLeft N C cut F.val)
  let R := liftCapFactor F.valᶜ (capRight N F.val)
  have pl : L.IsNonloop none := capLeft_mark_nonloop N C cut F.val h0
  have pr : R'.IsNonloop none := by
    by_contra hp
    let l := (freeMarkedHyperCut N F.val).1.toLinearMap
    let c := (freeMarkedHyperCut N F.val).2
    have H (B : Set (Option E)) (hB : Q.IsBase B) : l (baseVector B)=c := by
      rw [eq] at hB
      obtain ⟨U,V,hU,hV,hn,rfl⟩ :=
        (seriesJoin_base L R' none interL nL nR B).mp hB
      have nv : none∉V := fun hn=>hp (hV.indep.isNonloop_of_mem hn)
      have H := cap_mark_right_score N C cut F.property hU (old V hV) hn
      rw [←markedHyperCut_value] at H
      change l (baseVector (U∪V))-c=baseVector V none at H
      simpa [baseVector,nv,sub_eq_zero] using H
    obtain ⟨I,_,w,v,_,sw,hv,ex⟩ := mem_convexHull_iff_exists_fintype.mp hx
    have ev (i : I) : l (v i)=c := by
      obtain ⟨B,hB,e⟩ := hv i
      exact e ▸ H B hB
    have k : l x=c := by
      rw [←ex,map_sum]
      simp only [map_smul,smul_eq_mul,ev,←Finset.sum_mul,sw,one_mul]
    rw [←markedHyperCut_value] at hpos
    change 0<l x-c at hpos
    linarith
  have hclean : cleanGround (seriesJoin L R' none interL nL nR) := eq ▸ cq
  obtain ⟨hL,hR⟩ := series_clean_factors L R' none interL pl pr nL nR hclean
  rw [eq]
  exact seriesJoin_top_vanish_of_clean_factors L R' none interL nL nR hL hR

#print axioms marked_positive_cell_rankTop_zero
#print axioms marked_active_cell_series_model
end KiwiLean.Speyer.Structure.Penultimate
