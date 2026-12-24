module

public import KiwiLean.SpeyerP2bcSupport.P2cTwoSumProduct

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set Polynomial
open scoped BigOperators Classical

theorem circuitConnected_mapEmbedding_exact {D E : Type*} [Finite D] [Finite E]
    (M : Matroid D) (f : D ↪ E) (hm : CircuitConnected M) :
    CircuitConnected (M.mapEmbedding f) := by
  let N := M.mapEmbedding f
  apply (rankConnected_iff_circuitConnected N).mp
  intro A B Q
  have g : N.E=f '' M.E := rfl
  have hA : A⊆range f := (Q.2.2.2.1 ▸ subset_union_left : A⊆N.E).trans
    (g ▸ image_subset_range _ _)
  have hB : B⊆range f := (Q.2.2.2.1 ▸ subset_union_right : B⊆N.E).trans
    (g ▸ image_subset_range _ _)
  obtain ⟨U,eu⟩ := subset_range_iff_exists_image_eq.mp hA
  obtain ⟨V,ev⟩ := subset_range_iff_exists_image_eq.mp hB
  have RF : U∪V=M.E := by
    apply image_injective.mpr f.injective
    rw [Set.image_union,eu,ev,Q.2.2.2.1,g]
  have d : Disjoint U V := Set.disjoint_left.mpr fun x hx hy=>
    Set.disjoint_left.mp Q.2.2.1 (eu ▸ mem_image_of_mem f hx) (ev ▸ mem_image_of_mem f hy)
  have neU : U.Nonempty := by
    obtain ⟨x,hx⟩ := Q.1
    obtain ⟨y,hy,_⟩ := eu.symm ▸ hx
    exact ⟨y,hy⟩
  have neV : V.Nonempty := by
    obtain ⟨x,hx⟩ := Q.2.1
    obtain ⟨y,hy,_⟩ := ev.symm ▸ hx
    exact ⟨y,hy⟩
  have q := Q.2.2.2.2
  rw [←eu,←ev,g,zRank_mapEmbedding_image,zRank_mapEmbedding_image,zRank_mapEmbedding_image] at q
  exact (rankConnected_iff_circuitConnected M).mpr hm U V ⟨neU,neV,d,RF,q⟩

theorem actualG_mapEmbedding_clean {D E : Type*} [Finite D] [Finite E] (M : Matroid D)
    (f : D ↪ E) (hc : cleanGround M) (hm : CircuitConnected M) : actualG (M.mapEmbedding f)=actualG M := by
  let N := M.mapEmbedding f
  have g : N.E=f '' M.E := rfl
  by_cases h : M.E.Nonempty
  · have hn := cleanGround_size_two hc h
    let n := M.E.ncard-2
    obtain ⟨a,ha,haR⟩ := ground_chart_exists M n (by dsimp [n]; omega)
    let b := f ∘ a
    have hb : Function.Injective b := f.injective.comp ha
    have hbR : range b=N.E := by rw [show b=f ∘ a from rfl,range_comp,haR,g]
    have hN : cleanGround N := clean_mapEmbedding M f hc
    have e : N.comap b=M.comap a := by
      have g₁ := chart_ground N b hbR
      have g₂ := chart_ground M a haR
      apply matroid_eq_of_zRanks (g₁.trans g₂.symm)
      intro U _
      simp only [zRank,eRk_comap]
      rw [show b '' U = f '' (a '' U) by rw [image_image]; rfl]
      have hU : a '' U⊆M.E := by rw [←haR]; exact image_subset_range _ _
      exact congrArg (fun x : ℕ∞ => (x.toNat : ℤ)) (M.eRk_map f.injective.injOn hU)
    have hh : actualH N=actualH M := by
      calc
        actualH N = actualH (N.comap b) := (actualH_chart_eq N b hb hbR hN).symm
        _ = actualH (M.comap a) := congrArg actualH e
        _ = actualH M := actualH_chart_eq M a ha haR hc
    have hcN := circuitConnected_mapEmbedding_exact M f hm
    have heN : N.E.Nonempty := g.symm ▸ h.image f
    change actualG N=actualG M
    rw [actualG_connected N hcN heN (by have := cleanGround_size_two hN heN; omega),
      actualG_connected M hm h (by omega),hh]
  · have hM : M.E=∅ := not_nonempty_iff_eq_empty.mp h
    have hN : N.E=∅ := by rw [g,hM,image_empty]
    change actualG N = actualG M
    simp [actualG,hM,hN]

variable {E : Type*} [Finite E]

theorem twoSepSide_connected (M : Matroid E) {A B : Set E} (h : ProperTwoSeparation M A B)
    (hm : CircuitConnected M) : CircuitConnected (twoSepSide M A B) := by
  apply circuitConnected_mapEmbedding_exact
  apply (rankConnected_iff_circuitConnected _).mp
  exact marked_twoSep_factor_connected M ((rankConnected_iff_circuitConnected _).mpr hm) h

theorem twoSepSide_card (M : Matroid E) (A B : Set E) :
    (twoSepSide M A B).E.ncard = A.ncard+1 := by
  rw [twoSepSide_ground,ncard_insert_of_notMem (by rintro ⟨_,_,eq⟩; cases eq)]
  rw [Set.ncard_image_of_injective _ (@Option.some.inj E)]

set_option maxHeartbeats 1300000 in
theorem actualG_proper_twoSep_product (M : Matroid E) {A B : Set E}
    (h : ProperTwoSeparation M A B) (hm : CircuitConnected M) (cm : cleanGround M) :
    actualG (twoSepSide M A B)*actualG (twoSepSide M B A) = X*actualG M := by
  let L := twoSepSide M A B
  let R := twoSepSide M B A
  let N := M.mapEmbedding (someEmbed E)
  have hcL := twoSepSide_connected M h hm
  have hcR := twoSepSide_connected M (proper_two_sep_rank_swap M h) hm
  have hcN := circuitConnected_mapEmbedding_exact M (someEmbed E) hm
  have hL : 1< L.E.ncard := by rw [twoSepSide_card]; have := h.2.2.1; omega
  have hR : 1< R.E.ncard := by rw [twoSepSide_card]; have := h.2.2.2.1; omega
  have hN : 1< N.E.ncard := by
    change 1<(Option.some '' M.E).ncard
    rw [Set.ncard_image_of_injective _ (@Option.some.inj E)]
    rw [←h.2.1,ncard_union_eq h.1]
    have := h.2.2.1; have := h.2.2.2.1; omega
  have cL : cleanGround L := fun i hi => connected_nonloop_and_noncoloop L hcL hL hi
  have cR : cleanGround R := fun i hi => connected_nonloop_and_noncoloop R hcR hR hi
  have cN : cleanGround N := clean_mapEmbedding M (someEmbed E) cm
  obtain ⟨a,ha,haA⟩ := finite_set_chart (Option.some '' A)
  obtain ⟨b,hb,hbB⟩ := finite_set_chart (Option.some '' B)
  let f := jointChart none a b
  have hf := jointChart_inj none a b ha hb (by rw [haA,hbB]; exact h.1.image (someEmbed E).injective.injOn (Set.subset_univ A) (Set.subset_univ B))
    (by rw [haA]; rintro ⟨_,_,eq⟩; cases eq) (by rw [hbB]; rintro ⟨_,_,eq⟩; cases eq)
  have fL : L.E = range (f ∘ pivotIndexLeft 0 0) := by
    rw [jointChart_left,chart_range_cases,haA]; exact twoSepSide_ground M A B
  have fR : R.E = range (f ∘ pivotIndexRight 0 0) := by
    rw [jointChart_right,chart_range_cases,hbB]; exact twoSepSide_ground M B A
  have hI := twoSep_side_intersection M h
  have hp := (twoSepSide_pivot M h).2
  have hq := (twoSepSide_pivot M (proper_two_sep_rank_swap M h)).2
  have H : (seriesJoin L R none hI hp hq) ／ {none} = N := actual_twoSep_gluing M h
  have haP : 1 ≤ (Option.some '' A).ncard := by
    rw [Set.ncard_image_of_injective _ (@Option.some.inj E)]
    have := h.2.2.1; omega
  have hbP : 1 ≤ (Option.some '' B).ncard := by
    rw [Set.ncard_image_of_injective _ (@Option.some.inj E)]
    have := h.2.2.2.1; omega
  have HF : actualH L*actualH R=X*actualH N := by
    have V := actual_seriesH_product_chart L R f hf 0 0 0 fL fR hI hp hq haP hbP cL cR (H.symm ▸ cN)
    change actualH L*actualH R=X*actualH ((seriesJoin L R none hI hp hq) ／ {none}) at V
    exact H ▸ V
  change actualG L*actualG R=X*actualG M
  rw [←actualG_mapEmbedding_clean M (someEmbed E) cm hm,
    actualG_connected L hcL ((ncard_pos (s:=L.E)).mp (by omega)) hL,
    actualG_connected R hcR ((ncard_pos (s:=R.E)).mp (by omega)) hR,
    actualG_connected N hcN ((ncard_pos (s:=N.E)).mp (by omega)) hN]
  have V := congrArg (fun F : ℝ[X] => F.comp (C (-1)*X)) HF
  simp only [mul_comp,X_comp,C_neg,C_1] at V
  change (actualH L).comp (-1*X) * (actualH R).comp (-1*X) =
    -1*X*(actualH N).comp (-1*X) at V
  unfold gFromH
  simp only [pow_one,map_neg,map_one]
  linear_combination V

#print axioms actualG_proper_twoSep_product
end KiwiLean.Speyer.Structure.Cells
