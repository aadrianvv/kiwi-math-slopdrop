module

public import KiwiLean.SpeyerP2bcSupport.P2bCapRankInequalities
public import KiwiLean.SpeyerP2bcSupport.P2bBasePolytope

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

variable {E : Type*} [Fintype E]

def withMarkCoordinate (x : E→ℝ) (p : ℝ) : Option E→ℝ := fun i=>i.elim p x

theorem subsetMass_withMarkCoordinate (x : E→ℝ) (p : ℝ) (S : Set (Option E)) :
    subsetMass (withMarkCoordinate x p) S =
      subsetMass x (Option.some ⁻¹' S)+(if none∈S then p else 0) := by
  classical
  unfold subsetMass
  rw [Fintype.sum_option]
  simp [withMarkCoordinate,add_comm]

theorem subsetMass_subtype_image (x : E→ℝ) (F : Set E) [Fintype F] (Y : Set F) :
    subsetMass (x ∘ Subtype.val) Y = subsetMass x (Subtype.val '' Y) := by
  classical
  unfold subsetMass
  rw [←Finset.sum_filter,←Finset.sum_filter]
  refine Finset.sum_bij (fun i _=>i.val) ?_ (fun _ _ _ _ h=>Subtype.ext h) ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem_image_of_mem _ (Finset.mem_filter.mp hi).2⟩
  · intro j hj
    obtain ⟨i,hi,he⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,he⟩
  · intro i _
    rfl

theorem subsetMass_modular (x : E→ℝ) (F G : Set E) :
    subsetMass x F+subsetMass x G=subsetMass x (F∩G)+subsetMass x (F∪G) := by
  classical
  unfold subsetMass
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _=>by by_cases h : i∈F <;> by_cases k : i∈G <;> simp [h,k]

noncomputable def capMarkMatroid {E : Type*} [Finite E] (N : Matroid E) (C : Set E→Prop)
    (hC : ModularCutAxioms (zRank N) C) : Matroid (Option E) :=
  ((hC.markedRank_axioms (matroid_zRank_finite_axioms N))).matroid

theorem capMarkMatroid_rank {E : Type*} [Finite E] (N : Matroid E) (C : Set E→Prop)
    (hC : ModularCutAxioms (zRank N) C) (Y : Set (Option E)) :
    zRank (capMarkMatroid N C hC) Y = markedRank (zRank N) C Y :=
  FiniteRankAxioms.matroid_rank _ _

theorem capMarkMatroid_ground {E : Type*} [Finite E] (N : Matroid E) (C : Set E→Prop)
    (hC : ModularCutAxioms (zRank N) C) : (capMarkMatroid N C hC).E=univ := rfl

def spansRankCut {E : Type*} (N : Matroid E) (Y : Set E) : Prop :=
  zRank N Y=zRank N univ

theorem spansRankCut_modular {E : Type*} [Finite E] (N : Matroid E) :
    ModularCutAxioms (zRank N) (spansRankCut N) := by
  constructor
  · intro X Y h hX
    have H := zRank_mono N h
    have K := zRank_mono N (subset_univ Y)
    exact le_antisymm K (hX ▸ H)
  · intro X Y _ e hY
    exact e.trans hY
  · intro X Y hX hY e
    have U := zRank_mono N (subset_univ (X∪Y))
    have I := zRank_mono N (subset_univ (X∩Y))
    unfold spansRankCut at hX hY ⊢
    omega

omit [Fintype E] in
theorem cutOnSubtype_modular (N : Matroid E) (C : Set E→Prop)
    (hC : ModularCutAxioms (zRank N) C) (F : Set E) :
    ModularCutAxioms (zRank (N.comap (Subtype.val : F→E))) (fun X=>C (Subtype.val '' X)) := by
  have rank (X : Set F) : zRank (N.comap (Subtype.val : F→E)) X=zRank N (Subtype.val '' X) := by
    simp [zRank]
  constructor
  · intro X Y h hX
    exact hC.up (image_mono h) hX
  · intro X Y h e hY
    rw [rank,rank] at e
    exact hC.sameRank (image_mono h) e hY
  · intro X Y hX hY e
    simp only [rank,image_inter Subtype.val_injective,image_union] at e ⊢
    exact hC.inter hX hY e

theorem freeCap_inside_feasible (N : Matroid E) (C : Set E→Prop)
    (hC : ModularCutAxioms (zRank N) C) (x : E→ℝ) (p : ℝ) (F : Set E)
    (hF : C F) (hr : ∀ X,subsetMass x X≤zRank N X)
    (hf : freeCapFactorInequalities (zRank N) C (subsetMass x) p F) :
    let S := capMarkMatroid (N.comap (Subtype.val : F→E)) (fun X=>C (Subtype.val '' X))
      (cutOnSubtype_modular N C hC F)
    let y := withMarkCoordinate (x ∘ (Subtype.val : F→E)) ((zRank N F:ℝ)-subsetMass x F)
    y∈matroidBasePolytope S := by
  classical
  let S := capMarkMatroid (N.comap (Subtype.val : F→E)) (fun X=>C (Subtype.val '' X))
      (cutOnSubtype_modular N C hC F)
  let t : ℝ := (zRank N F:ℝ)-subsetMass x F
  let y := withMarkCoordinate (x ∘ (Subtype.val : F→E)) t
  change y∈matroidBasePolytope S
  apply finite_rank_region_mem_base_polytope S (capMarkMatroid_ground _ _ _) y
  · intro X
    let U : Set E := Subtype.val '' (Option.some ⁻¹' X)
    have hUF : U⊆F := by rintro _ ⟨i,_,rfl⟩; exact i.property
    change subsetMass (withMarkCoordinate _ _) X ≤ _
    rw [subsetMass_withMarkCoordinate,subsetMass_subtype_image]
    change subsetMass x U+(if none∈X then t else 0)≤(zRank S X:ℝ)
    rw [capMarkMatroid_rank,markedRank]
    have K : zRank (N.comap (Subtype.val : F→E)) (Option.some ⁻¹' X)=zRank N U := by simp [U,zRank]
    rw [K]
    by_cases h : none∈X
    · by_cases cU : C U
      · have J := hf.2.2 U hUF
        rw [ite_eq_left cU] at J
        simpa [U,h,cU,t] using J
      · have J := hf.2.2 U hUF
        rw [ite_eq_right cU] at J
        simpa [U,h,cU,t] using J
    · simpa [h] using hr U
  · have H : Subtype.val '' (Option.some ⁻¹' (univ : Set (Option F)))=F := by ext i; simp
    change subsetMass (withMarkCoordinate _ _) univ=_
    rw [subsetMass_withMarkCoordinate,subsetMass_subtype_image,H,capMarkMatroid_rank,markedRank]
    have K : zRank (N.comap (Subtype.val : F→E)) (Option.some ⁻¹' (univ : Set (Option F)))=zRank N F := by
      rw [zRank,eRk_comap,H,zRank]
    rw [K]
    simp [hF,t]

theorem subsetMass_mono (x : E→ℝ) (hx : ∀ i,0≤x i) : Monotone (subsetMass x) := by
  intro F G hFG
  unfold subsetMass
  apply Finset.sum_le_sum
  intro i _
  by_cases h : i∈F
  · simp [h,hFG h]
  · by_cases k : i∈G <;> simp [h,k,hx]

theorem freeCap_outside_feasible (N : Matroid E) (C : Set E→Prop)
    (x : E→ℝ) (p : ℝ) (F : Set E) (hg : N.E=univ) (hx : ∀ i,0≤x i)
    (hF : subsetMass x F≤zRank N F) (hp : p≤1)
    (ht : subsetMass x univ+p=zRank N univ)
    (hf : freeCapFactorInequalities (zRank N) C (subsetMass x) p F) :
    let Q := (N ／ F).comap (Subtype.val : (Fᶜ : Set E)→E)
    let T := capMarkMatroid Q (spansRankCut Q) (spansRankCut_modular Q)
    let y := withMarkCoordinate (x ∘ (Subtype.val : (Fᶜ : Set E)→E)) (capValue (zRank N) (subsetMass x) p F)
    y∈matroidBasePolytope T := by
  classical
  let Q := (N ／ F).comap (Subtype.val : (Fᶜ : Set E)→E)
  let T := capMarkMatroid Q (spansRankCut Q) (spansRankCut_modular Q)
  let s := capValue (zRank N) (subsetMass x) p F
  let y := withMarkCoordinate (x ∘ (Subtype.val : (Fᶜ : Set E)→E)) s
  change y∈matroidBasePolytope T
  have hs : s ≤ 1 := by dsimp [s,capValue]; linarith
  have qr (U : Set (Fᶜ : Set E)) :
      zRank Q U=zRank N (F∪Subtype.val '' U)-zRank N F := by
    have H := zRank_contract_add N (hg.symm ▸ subset_univ F)
      (show Subtype.val '' U ⊆ N.E\F by rintro _ ⟨i,_,rfl⟩; exact ⟨hg ▸ mem_univ _,i.property⟩)
    rw [union_comm] at H
    have C : zRank Q U=zRank (N ／ F) (Subtype.val '' U) := by simp [Q,zRank]
    omega
  have E' : Subtype.val '' (univ : Set (Fᶜ : Set E))=Fᶜ := by ext i; simp
  have qrFull : zRank Q univ=zRank N univ-zRank N F := by rw [qr,E',union_compl_self]
  have massFull : subsetMass x Fᶜ+s=(zRank Q univ:ℝ) := by
    have P := subsetMass_modular x F Fᶜ
    rw [inter_compl_self,union_compl_self,show subsetMass x ∅=0 by simp [subsetMass],zero_add] at P
    rw [qrFull]
    unfold s capValue
    push_cast
    linarith
  apply finite_rank_region_mem_base_polytope T (capMarkMatroid_ground _ _ _) y
  · intro X
    let V : Set (Fᶜ : Set E) := Option.some ⁻¹' X
    let U : Set E := Subtype.val '' V
    have hUF : U⊆Fᶜ := by rintro _ ⟨i,_,rfl⟩; exact i.property
    have H : subsetMass x U≤(zRank Q V:ℝ) := by
      rw [qr]
      push_cast
      exact hf.2.1 U hUF
    change subsetMass (withMarkCoordinate _ _) X≤_
    rw [subsetMass_withMarkCoordinate,subsetMass_subtype_image x (Fᶜ : Set E)]
    change subsetMass x U+(if none∈X then s else 0)≤(zRank T X:ℝ)
    rw [capMarkMatroid_rank,markedRank]
    by_cases h : none∈X
    · by_cases hS : spansRankCut Q V
      · have C := subsetMass_mono x hx hUF
        have K := massFull
        rw [←hS] at K
        have J : subsetMass x U+s≤(zRank Q V:ℝ) := by linarith
        simpa [h,hS,V] using J
      · have J : subsetMass x U+s≤(zRank Q V:ℝ)+1 := by linarith
        simpa [h,hS,V] using J
    · simpa [h,V] using H
  · change subsetMass (withMarkCoordinate _ _) univ=_
    rw [subsetMass_withMarkCoordinate,subsetMass_subtype_image x (Fᶜ : Set E),capMarkMatroid_rank,markedRank]
    simpa [E',spansRankCut] using massFull


#print axioms freeCap_inside_feasible
#print axioms freeCap_outside_feasible
end KiwiLean.Speyer.Structure.Penultimate
