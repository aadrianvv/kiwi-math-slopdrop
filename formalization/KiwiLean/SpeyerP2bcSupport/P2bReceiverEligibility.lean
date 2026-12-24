module

public import KiwiLean.SpeyerP2bcSupport.P2bInteriorRankConverse

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators
variable {E : Type} [Fintype E]

theorem base_const_inter_of_left_factor (L R : Matroid E) (hd : Disjoint L.E R.E)
    {A : Set E} {r : ℤ}
    (h : ∀ B,(L.disjointSum R hd).IsBase B → zCard (B∩A)=r) :
    ∃ k : ℤ, ∀ B,L.IsBase B → zCard (B∩A)=k := by
  obtain ⟨V,hV⟩ := R.exists_isBase
  refine ⟨r-zCard (V∩A),fun U hU=>?_⟩
  have hdUV : Disjoint U V := hd.mono hU.subset_ground hV.subset_ground
  have hu : (U∪V)∩L.E=U := by
    ext x
    have H := (Set.disjoint_left.mp hd) (a:=x)
    have K : x∈U→x∈L.E := fun h=>hU.subset_ground h
    have K' : x∈V→x∈R.E := fun h=>hV.subset_ground h
    simp only [mem_union,mem_inter_iff]
    tauto
  have hv : (U∪V)∩R.E=V := by
    ext x
    have H := (Set.disjoint_left.mp hd) (a:=x)
    have K : x∈U→x∈L.E := fun h=>hU.subset_ground h
    have K' : x∈V→x∈R.E := fun h=>hV.subset_ground h
    simp only [mem_union,mem_inter_iff]
    tauto
  have HB : (L.disjointSum R hd).IsBase (U∪V) :=
    disjointSum_isBase_iff.mpr ⟨hu.symm ▸ hU,hv.symm ▸ hV,
      union_subset_union hU.subset_ground hV.subset_ground⟩
  have Z := h _ HB
  rw [union_inter_distrib_right,zCard_union (hdUV.mono inter_subset_left inter_subset_left)] at Z
  omega

theorem saturated_cut_does_not_split_connected_factor (L R : Matroid E) (hd : Disjoint L.E R.E)
    (hc : CircuitConnected L) {A : Set E}
    (h : ∀ B,(L.disjointSum R hd).IsBase B → (L.disjointSum R hd).IsBasis (B∩A) A) :
    L.E⊆A ∨ Disjoint L.E A := by
  obtain ⟨k,hk⟩ := base_const_inter_of_left_factor L R hd
    (fun B hB=>(zRank_eq_zCard_of_basis (h B hB)).symm)
  by_cases hh : L.E⊆A
  · exact Or.inl hh
  · right
    by_contra hn
    have ne : (L.E∩A).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr (fun e=>hn (Set.disjoint_iff_inter_eq_empty.mpr e))
    have co : (L.E\(L.E∩A)).Nonempty := by
      obtain ⟨i,hi,hni⟩ := Set.not_subset.mp hh
      exact ⟨i,hi,fun h=>hni h.2⟩
    have K (B : Set E) (hB : L.IsBase B) : zCard (B∩(L.E∩A))=k := by
      rw [←inter_assoc,inter_eq_left.mpr hB.subset_ground]
      exact hk B hB
    exact ((rankConnected_iff_circuitConnected L).mpr hc) _ _
      (rankSplit_of_constant_base_inter L inter_subset_left ne co K)

theorem basePolytope_subset_rank (Q S : Matroid E) (sub : matroidBasePolytope Q ⊆ matroidBasePolytope S)
    {A : Set E} (hA : A⊆Q.E) : zRank Q A≤zRank S A := by
  obtain ⟨B,hB⟩ := Q.exists_isBasis A hA
  obtain ⟨D,hD,hBD⟩ := hB.indep.exists_isBase_superset
  have K := basePolytope_rank_bounds (sub (baseVector_mem_polytope_iff.mpr hD)) A
  rw [subsetMass_baseVector] at K
  have H : zCard B≤zCard (D∩A) := by
    exact Int.ofNat_le.mpr (ENat.toNat_le_toNat (encard_le_encard
      (subset_inter hBD hB.subset)) (finite_encard _))
  rw [zRank_eq_zCard_of_basis hB]
  exact H.trans (by exact_mod_cast K)

theorem clean_saturated_proper_rank_lt (Q : Matroid E) (hq : cleanGround Q)
    {D : Set E} (hD : D⊂Q.E)
    (h : ∀ B,Q.IsBase B → Q.IsBasis (B∩D) D) :
    zRank Q D<zRank Q Q.E := by
  obtain ⟨i,hi,hn⟩ := Set.exists_of_ssubset hD
  obtain ⟨B,hB,hBi⟩ := (hq i hi).1.exists_mem_isBase
  have ub : B∩D ⊂ B := inter_subset_left.ssubset_of_ne (by intro eq; exact hn (eq.symm ▸ hBi).2)
  rw [zRank_eq_zCard_of_basis (h B hB),zRank_eq_zCard_of_basis hB.isBasis_ground]
  rw [zCard_ncard,zCard_ncard]
  exact_mod_cast Set.ncard_lt_ncard ub

theorem marked_receiver_interior_of_exterior_defect
    (N : Matroid E) (C : Set E→Prop) (cut : ModularCutAxioms (zRank N) C)
    (hAll : C (univ : Set E)) {F : Set E} (hF : C F) (R : Matroid (Option E))
    (hR : R.E=(markedOldSet F)ᶜ)
    (hd : Disjoint ((capMarkMatroid N C cut) ↾ markedOldSet F).E R.E)
    (hL : CircuitConnected ((capMarkMatroid N C cut) ↾ markedOldSet F))
    (hQ : cleanGround (((capMarkMatroid N C cut) ↾ markedOldSet F).disjointSum R hd))
    (sub : matroidBasePolytope (((capMarkMatroid N C cut) ↾ markedOldSet F).disjointSum R hd)⊆matroidBasePolytope (capMarkMatroid N C cut))
    (defect : ∀ D : Set E, D.Nonempty → Option.some '' D⊆R.E →
      (∀ B,R.IsBase B → R.IsBasis (B∩Option.some '' D) (Option.some '' D)) →
      zRank R (Option.some '' D)<zRank N D)
    {x : Option E→ℝ} (hx : x∈intrinsicInterior ℝ (matroidBasePolytope (((capMarkMatroid N C cut) ↾ markedOldSet F).disjointSum R hd))) :
    x∈intrinsicInterior ℝ (matroidBasePolytope (freeMarked N)) := by
  classical
  let S := capMarkMatroid N C cut
  let X := markedOldSet F
  let T := freeMarked N
  let L := S ↾ X
  let Q := L.disjointSum R hd
  change cleanGround Q at hQ
  change matroidBasePolytope Q ⊆ matroidBasePolytope S at sub
  have gL : L.E=X := restrict_ground_eq
  have qG : Q.E=univ := by rw [disjointSum_ground_eq,restrict_ground_eq,hR,union_compl_self]
  have tG : T.E=univ := capMarkMatroid_ground _ _ _
  have subT : matroidBasePolytope Q⊆matroidBasePolytope T :=
    fun _ h=>marked_specialized_mem_free N C cut hAll (sub h)
  have tr : zRank Q Q.E=zRank T T.E := by
    obtain ⟨B,hB⟩ := Q.exists_isBase
    have HT := baseVector_mem_polytope_iff.mp (subT (baseVector_mem_polytope_iff.mpr hB))
    exact (card_base_to_rank Q hB).symm.trans (card_base_to_rank T HT)
  apply interior_weak_matroid_rank_criterion T Q tG qG subT hx
  intro D hD hDu sat
  rcases saturated_cut_does_not_split_connected_factor L R hd hL sat with h|h
  · have hX : X⊆D := gL ▸ h
    have hm : none∈D := hX (mem_insert _ _)
    let W := Option.some ⁻¹' D
    have wF : F⊆W := fun j hj=>hX (mem_insert_of_mem _ (mem_image_of_mem _ hj))
    have CW : C W := cut.up wF hF
    by_cases spans : spansRankCut N W
    · have hp : zRank T D=zRank T T.E := by
        change zRank (capMarkMatroid N (spansRankCut N) (spansRankCut_modular N)) D=_
        rw [tG]
        change zRank (capMarkMatroid N (spansRankCut N) (spansRankCut_modular N)) D=
          zRank (capMarkMatroid N (spansRankCut N) (spansRankCut_modular N)) univ
        rw [capMarkMatroid_rank,capMarkMatroid_rank,markedRank,markedRank]
        have rW : zRank N (Option.some ⁻¹' D)=zRank N univ := spans
        simp [hm,spansRankCut,rW]
      have hpQ : D⊂Q.E := (qG ▸ subset_univ D).ssubset_of_ne (by rwa [qG])
      rw [hp,←tr]
      exact clean_saturated_proper_rank_lt Q hQ hpQ sat
    · have hp : zRank T D=zRank N W+1 := by
        change zRank (capMarkMatroid N (spansRankCut N) (spansRankCut_modular N)) D=_
        rw [capMarkMatroid_rank,markedRank]
        simp [hm,show ¬spansRankCut N (Option.some ⁻¹' D) from spans,W]
      have hs : zRank S D=zRank N W := by
        rw [capMarkMatroid_rank,markedRank]
        simp [show C (Option.some ⁻¹' D) from CW,W]
      have K := basePolytope_subset_rank Q S sub (qG ▸ subset_univ D)
      omega
  · have hX : Disjoint X D := gL ▸ h
    have hm : none∉D := fun h=>disjoint_left.mp hX (mem_insert _ _) h
    let W := Option.some ⁻¹' D
    have im : Option.some '' W=D := by ext i; cases i <;> simp [W,hm]
    have wne : W.Nonempty := by
      obtain ⟨i,hi⟩ := hD
      cases i with
      | none => exact (hm hi).elim
      | some j => exact ⟨j,hi⟩
    have dg : D⊆R.E := by
      rw [hR]
      exact fun _ hi=>fun h=>disjoint_left.mp hX h hi
    have rg : zRank Q D=zRank R D := by
      have hh := congrArg (fun (M : Matroid (Option E))=>zRank M D)
        (restrict_disjointSum_right_explicit L R hd)
      simpa [Q,zRank,restrict_eRk_eq _ dg] using hh
    have trk : zRank T D=zRank N W := by
      rw [show T=capMarkMatroid N (spansRankCut N) (spansRankCut_modular N) from rfl,capMarkMatroid_rank,markedRank]
      simp [hm,W]
    have satR (B : Set (Option E)) (hB : R.IsBase B) : R.IsBasis (B∩D) D := by
      obtain ⟨U,hU⟩ := L.exists_isBase
      have HU : (U∪B)∩L.E=U := by
        ext i
        have K := (Set.disjoint_left.mp hd) (a:=i)
        have ku : i∈U→i∈L.E := fun h=>hU.subset_ground h
        have kb : i∈B→i∈R.E := fun h=>hB.subset_ground h
        simp only [mem_union,mem_inter_iff]
        tauto
      have HB : (U∪B)∩R.E=B := by
        ext i
        have K := (Set.disjoint_left.mp hd) (a:=i)
        have ku : i∈U→i∈L.E := fun h=>hU.subset_ground h
        have kb : i∈B→i∈R.E := fun h=>hB.subset_ground h
        simp only [mem_union,mem_inter_iff]
        tauto
      have H : Q.IsBase (U∪B) := disjointSum_isBase_iff.mpr ⟨HU.symm ▸ hU,HB.symm ▸ hB,
        union_subset_union hU.subset_ground hB.subset_ground⟩
      have EE : (U∪B)∩D=B∩D := by
        ext j
        have K := (Set.disjoint_left.mp hd) (a:=j)
        have ku : j∈U→j∈L.E := fun h=>hU.subset_ground h
        have kd : j∈D→j∈R.E := fun h=>dg h
        simp only [mem_union,mem_inter_iff]
        tauto
      have b := zRank_eq_zCard_of_basis (sat _ H)
      rw [rg,EE] at b
      exact basis_of_indep_card_eq (hB.indep.inter_right _) inter_subset_right dg b.symm
    rw [rg,trk]
    have K := defect W wne (im.symm ▸ dg) (fun B hB=>im.symm ▸ satR B hB)
    rwa [im] at K

#print axioms marked_receiver_interior_of_exterior_defect
#print axioms clean_saturated_proper_rank_lt
#print axioms saturated_cut_does_not_split_connected_factor
end KiwiLean.Speyer.Structure.Penultimate
