module

public import KiwiLean.SpeyerP2bcSupport.P2bReserveFacetBounds
public import KiwiLean.SpeyerP2bcSupport.P2bReserveActivity
public import KiwiLean.SpeyerP2bcSupport.P2bReserveChartCount
public import KiwiLean.SpeyerP2bcSupport.P2bChartCommonBox

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

theorem activity_facet_injOn_bases {E : Type*} [Fintype E] (M : Matroid E)
    (hN : ∀ i∈M.E,M.IsNonloop i) (w : Set E→ℝ) :
    Set.InjOn (activityFacet M hN w) {B | (diagonalDilworth M hN).IsBase B} := by
  intro A hA B hB e
  ext i
  rw [←activity_facet_both_iff M hN w hA i,←activity_facet_both_iff M hN w hB i,e]

theorem activity_facet_card {E : Type*} [Fintype E] (M : Matroid E)
    (hN : ∀ i∈M.E,M.IsNonloop i) (w : Set E→ℝ) {B : Set E} (hB : (diagonalDilworth M hN).IsBase B) :
    (activityFacet M hN w B).ncard=M.E.ncard+(diagonalDilworth M hN).eRank.toNat := by
  classical
  let T := (Set.toFinite (activityFacet M hN w B)).toFinset
  have U : (Finset.univ.filter (fun i=>(true,i)∈T ∨ (false,i)∈T) : Set E)=M.E := by
    ext i
    simp only [Finset.coe_filter,mem_ofPred_eq,Finset.mem_univ,true_and,T,
      Set.Finite.mem_toFinset,activityFacet,Bool.false_eq_true,true_iff,false_iff]
    tauto
  have I : (Finset.univ.filter (fun i=>(true,i)∈T ∧ (false,i)∈T) : Set E)=B := by
    ext i
    simp only [Finset.coe_filter,mem_ofPred_eq,Finset.mem_univ,true_and,T,
      Set.Finite.mem_toFinset]
    exact activity_facet_both_iff M hN w hB i
  have c := bool_tag_card T
  simp only [←Set.ncard_coe_finset,U,I] at c
  have h : (diagonalDilworth M hN).eRank.toNat=B.ncard := by rw [←hB.encard_eq_eRank]; rfl
  rw [h,←c]
  exact congrArg Set.ncard (Set.Finite.coe_toFinset (Set.toFinite _)).symm

theorem activity_facet_missing_true_iff {E : Type*} [Fintype E] (M : Matroid E)
    (hg : M.E=univ) (hN : ∀ i∈M.E,M.IsNonloop i) (w : Set E→ℝ)
    {B : Set E} (hB : (diagonalDilworth M hN).IsBase B) :
    (∀ x∉activityFacet M hN w B, x.1=true) ↔
      ActivityOneSide M (diagonalDilworth M hN) w false B := by
  refine ⟨fun h=>⟨hB,?_⟩,fun h=>?_⟩
  · intro j hj
    have H : (false,j)∈activityFacet M hN w B := by
      by_contra hn
      exact Bool.false_ne_true (h (false,j) hn)
    simpa [activityFacet,hj.2] using H.2
  · rintro ⟨b,j⟩ hn
    cases b
    · exfalso
      apply hn
      have jg : j∈M.E := hg ▸ mem_univ j
      refine ⟨jg,?_⟩
      by_cases jb : j∈B
      · exact Or.inl jb
      · exact Or.inr (h.2 j ⟨jg,jb⟩).symm
    · rfl

theorem reindex_weighted_tags {I J U : Type*} [Fintype I] [Fintype J] [DecidableEq U]
    (T : I→Finset U) (C : J→Finset U) (hC : Function.Injective C)
    (W : I→ℝ) (P : Finset U→Prop)
    (eq : ∀ i, P (T i) ↔ ∃ j, C j=T i)
    (mass : ∀ j, (∑ i, if T i=C j then W i else 0)=1) :
    (∑ i, if P (T i) then W i else 0) = Fintype.card J := by
  calc
    _ = ∑ i,∑ j, if T i=C j then W i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : P (T i)
      · obtain ⟨j,hj⟩ := (eq i).mp hi
        rw [ite_eq_left hi,Finset.sum_eq_single j,ite_eq_left hj.symm]
        · intro j' _ hn
          exact ite_eq_right (fun h=>hn (hC (h.symm.trans hj.symm)))
        · simp
      · rw [ite_eq_right hi,Finset.sum_eq_zero]
        exact fun j _=>ite_eq_right (fun h=>hi ((eq i).mpr ⟨j,h.symm⟩))
    _ = ∑ j,∑ i, if T i=C j then W i else 0 := Finset.sum_comm
    _ = _ := by simp [mass]

theorem reserve_activity_fin_of_expected {n : ℕ} (M : Matroid (Fin (n+2))) (hg : M.E=univ)
    (hN : ∀ i∈M.E,M.IsNonloop i) (w₁ w₂ : Fin (n+2)→ℝ)
    (hgen : LinearIndependent ℚ (fun i=>w₁ i-w₂ i))
    (hr : 1≤M.eRank.toNat)
    (he : (diagonalDilworth M hN).eRank.toNat=2*M.eRank.toNat-1) :
    rankTop (addFreePoint M) =
      Nat.card (oneSideBases M (diagonalDilworth M hN) (baseScore (fun i=>w₁ i-w₂ i)) false) := by
  classical
  let D := diagonalDilworth M hN
  let weight := baseScore (fun i=>w₁ i-w₂ i)
  let J := oneSideBases M D weight false
  let : Fintype J := by unfold J oneSideBases; exact Fintype.ofFinite _
  obtain ⟨R,hcap,hbox⟩ := chart_common_box M w₁ w₂
  let l : Fin (n+2)→ℝ := fun _=>-R
  let u : Fin (n+2)→ℝ := fun _=>R
  let I := RawTropicalProfiles w₁ w₂ l u
  let : Fintype I := Fintype.ofFinite I
  let T (i : I) := rawChartTag M w₁ w₂ l u i
  let W (i : I) : ℝ := rawChartWeight w₁ w₂ l u i
  let C (j : J) := (Set.toFinite (activityFacet M hN weight j.val)).toFinset
  let k := n+2-D.eRank.toNat
  have dground : D.E=univ := hg
  have bd := eRank_nat_le_size D dground
  have arith : k+(n+1)=2*(n+2-M.eRank.toNat) := by
    change D.eRank.toNat=2*M.eRank.toNat-1 at he
    dsimp [k]; omega
  have cardCompl (F : Finset (Bool×Fin (n+2))) :
      (Finset.univ\F).card=2*(n+2)-F.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_prod,
      Fintype.card_bool,Fintype.card_fin]
  have Ccard (j : J) : (C j).card=n+2+D.eRank.toNat := by
    simp [C,←Set.ncard_coe_finset,activity_facet_card _ _ _ j.2.1,hg,D]
  have hT := fun i : I=>rawChart_profile_covers_and_basis M hg hN w₁ w₂ l u hgen i
  have cT (i : I) : (T i).card≤n+2+D.eRank.toNat := (hT i).1
  have hmin (i : I) : k≤(Finset.univ\T i).card := by rw [cardCompl]; dsimp [k]; have b := cT i; omega
  have hsize (i : I) : (Finset.univ\T i).card=k ↔ (T i).card=n+2+D.eRank.toNat := by
    rw [cardCompl]; dsimp [k]; have b := cT i; omega
  have eq (i : I) : ((Finset.univ\T i).card=k ∧ (∀ x∈Finset.univ\T i,x.1=true)) ↔
      ∃ j : J,C j=T i := by
    constructor
    · rintro ⟨a,b⟩
      obtain ⟨B,hB,hF⟩ := (hT i).2 ((hsize i).mp a)
      have law : ActivityOneSide M D weight false B :=
        (activity_facet_missing_true_iff M hg hN weight hB).mp
          (fun x hx=>b x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hd=>hx (hF ▸ hd)⟩))
      refine ⟨⟨B,law⟩,?_⟩
      apply Finset.coe_injective
      simpa [C] using hF.symm
    · rintro ⟨j,hj⟩
      have A : (T i).card=n+2+D.eRank.toNat := by rw [←hj,Ccard]
      refine ⟨(hsize i).mpr A, fun x hx=>?_⟩
      apply (activity_facet_missing_true_iff M hg hN weight j.2.1).mpr j.2 x
      have h := (Finset.mem_sdiff.mp hx).2
      rw [←hj] at h
      simpa [C] using h
  have mass (j : J) : ∑ i : I, (if T i=C j then W i else 0)=1 := by
    have d : (globalRawDemand M w₁ w₂ (C j)).Nonempty := by
      obtain ⟨p,hp⟩ := activity_facet_tropical_exact M hN w₁ w₂ hgen j.2.1
      refine ⟨p,fun x hx=>?_⟩
      have H : x∈activityFacet M hN weight j.val := by simpa [C] using hx
      have K : x∈twoTropicalLabels M w₁ w₂ p := hp.symm ▸ H
      rcases x with ⟨_ | _,j⟩ <;> exact K
    have E := rawDemand_euler_exact M w₁ w₂ l u (C j)
    change (∑ i : I,(if C j⊆T i then (1:ℚ) else 0)*rawChartWeight w₁ w₂ l u i)= _ at E
    rw [ite_eq_left ((hbox _).mpr d)] at E
    have E' (i : I) : C j⊆T i ↔ T i=C j := by
      refine ⟨fun h=>(Finset.eq_of_subset_of_card_le h (by rw [Ccard]; exact cT i)).symm,
        fun h=>h ▸ Subset.rfl⟩
    simp only [E'] at E
    have q := congrArg (fun x : ℚ=>(x:ℝ)) E
    push_cast at q
    refine Eq.trans ?_ q
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : T i=C j <;> simp [h,W]
  have inj : Function.Injective C := by
    intro i j h
    apply Subtype.ext
    apply activity_facet_injOn_bases M hN weight i.2.1 j.2.1
    have H := congrArg (fun F : Finset (Bool×Fin (n+2)) => (F : Set (Bool×Fin (n+2)))) h
    simpa [C] using H
  let z : Fin (n+2)→ℝ := fun i=>i.val
  have hz : Function.Injective z := by
    intro i j h
    apply Fin.ext
    dsimp [z] at h
    exact_mod_cast h
  have gen' : LinearIndependent ℚ (w₂-w₁) := by
    have H := hgen.neg
    convert H using 1
    funext j
    simp
  rw [reserve_eq_oneSide_chart M hg (fun i=>hN i (hg ▸ mem_univ i)) z w₁ w₂ l u hz gen' hcap
    k arith hr hmin]
  change _ = (Nat.card J : ℝ)
  rw [Nat.card_eq_fintype_card]
  have E := reindex_weighted_tags T C inj W (fun S=>(Finset.univ\S).card=k ∧
    ∀ x∈Finset.univ\S,x.1=true) eq mass
  refine Eq.trans ?_ E
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (Finset.univ\T i).card=k ∧ ∀ x∈Finset.univ\T i,x.1=true <;>
    simp [h,T,W] at *

#print axioms reserve_activity_fin_of_expected
end KiwiLean.Speyer.Structure.Cells
