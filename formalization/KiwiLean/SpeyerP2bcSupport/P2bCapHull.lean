module

public import KiwiLean.SpeyerP2bcSupport.P2bCapFactorMatroids
public import KiwiLean.SpeyerP2bcSupport.P2bCapMixture

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

variable {E : Type*} [Fintype E]

noncomputable def capCoordinateInclusion (F : Set E) :
    (Option F→ℝ)→ₗ[ℝ](Option E→ℝ) where
  toFun y i := match i with
    | none => y none
    | some e => if h : e∈F then y (some ⟨e,h⟩) else 0
  map_add' x y := by
    funext i
    cases i with
    | none => rfl
    | some e => by_cases h : e∈F <;> simp [h]
  map_smul' c x := by
    funext i
    cases i with
    | none => rfl
    | some e => by_cases h : e∈F <;> simp [h]

noncomputable def eligibleCapVertices (F : Set E) (S : Matroid (Option F))
    (T : Matroid (Option (Fᶜ : Set E))) : Set (Option E→ℝ) :=
  {z | ∃ b c, S.IsBase b ∧ T.IsBase c ∧ ¬(none∈b ∧ none∈c) ∧
        z=capCoordinateInclusion F (baseVector b)+capCoordinateInclusion Fᶜ (baseVector c)}

omit [Fintype E] in
theorem matroidCap_mem_eligible_hull (F : Set E) (S : Matroid (Option F))
    (T : Matroid (Option (Fᶜ : Set E))) (u : Option F→ℝ)
    (v : Option (Fᶜ : Set E)→ℝ)
    (hu : u∈matroidBasePolytope S) (hv : v∈matroidBasePolytope T)
    (hmark : u none+v none≤1) :
    capCoordinateInclusion F u + capCoordinateInclusion Fᶜ v ∈
      convexHull ℝ (eligibleCapVertices F S T) := by
  classical
  obtain ⟨I,_,a,x,ha,sa,hx,ux⟩ := mem_convexHull_iff_exists_fintype.mp hu
  obtain ⟨J,_,b,y,hb,sb,hy,vy⟩ := mem_convexHull_iff_exists_fintype.mp hv
  let X : I→Set (Option F) := fun i=>((hx i).choose)
  let Y : J→Set (Option (Fᶜ : Set E)) := fun j=>((hy j).choose)
  have ex (i : I) : x i=baseVector (X i) := (hx i).choose_spec.2.symm
  have ey (j : J) : y j=baseVector (Y j) := (hy j).choose_spec.2.symm
  let f (i : I) := decide (none∈X i)
  let g (j : J) := decide (none∈Y j)
  have xmark : u none = ∑ i,if f i then a i else 0 := by
    rw [←ux]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ex]
    exact Finset.sum_congr rfl fun i _=>by by_cases h : none∈X i <;> simp [f,h,baseVector]
  have ymark : v none = ∑ j,if g j then b j else 0 := by
    rw [←vy]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ey]
    exact Finset.sum_congr rfl fun j _=>by by_cases h : none∈Y j <;> simp [g,h,baseVector]
  rw [xmark,ymark] at hmark
  rw [←ux,←vy]
  refine convexHull_mono ?_
    (cap_mixture_mem_convexHull a b x y f g (capCoordinateInclusion F) (capCoordinateInclusion Fᶜ)
      ha hb sa sb hmark)
  rintro z ⟨i,j,h,eq⟩
  have H : ¬(none∈X i ∧ none∈Y j) := by simpa [f,g] using h
  exact ⟨X i,Y j,(hx i).choose_spec.1,(hy j).choose_spec.1,H,by simpa only [ex,ey] using eq⟩

theorem freeCapRegion_mem_clipped_hull (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (x : E→ℝ) (p : ℝ) (F : Set E)
    (hg : N.E=univ) (cx : ∀ i,0≤x i) (hF : C F) (hAll : C (univ : Set E))
    (hr : ∀ U,subsetMass x U≤zRank N U) (hp : p≤1)
    (ht : subsetMass x univ+p=zRank N univ)
    (hcap : freeCapRegion (zRank N) C (subsetMass x) p F) :
    let S := capMarkMatroid (N.comap (Subtype.val : F→E)) (fun X=>C (Subtype.val '' X))
      (cutOnSubtype_modular N C cut F)
    let Q := (N ／ F).comap (Subtype.val : (Fᶜ : Set E)→E)
    let T := capMarkMatroid Q (spansRankCut Q) (spansRankCut_modular Q)
    withMarkCoordinate x p∈convexHull ℝ (eligibleCapVertices F S T) := by
  classical
  have K := (freeCapRegion_iff_factors (zRank N) C (zRank_submod N) cut (subsetMass x) p F
    hF hAll (by simp [subsetMass]) (subsetMass_modular x) hr hp ht).mp hcap
  have U := freeCap_inside_feasible N C cut x p F hF hr K
  have V := freeCap_outside_feasible N C x p F hg cx (hr F) hp ht K
  let t : ℝ := (zRank N F:ℝ)-subsetMass x F
  let s : ℝ := capValue (zRank N) (subsetMass x) p F
  let u := withMarkCoordinate (x ∘ (Subtype.val : F→E)) t
  let v := withMarkCoordinate (x ∘ (Subtype.val : (Fᶜ : Set E)→E)) s
  have hsum : u none+v none≤1 := by dsimp [u,v,withMarkCoordinate,t,s,capValue]; linarith
  have H := matroidCap_mem_eligible_hull F _ _ u v U V hsum
  have eq : capCoordinateInclusion F u + capCoordinateInclusion Fᶜ v=withMarkCoordinate x p := by
    funext j
    cases j with
    | none =>
      change t+s=p
      unfold t s capValue
      ring
    | some i =>
      by_cases hi : i∈F
      · simp [capCoordinateInclusion,u,v,withMarkCoordinate,hi]
      · simp [capCoordinateInclusion,u,v,withMarkCoordinate,hi]
  rwa [eq] at H


#print axioms matroidCap_mem_eligible_hull
#print axioms freeCapRegion_mem_clipped_hull
end KiwiLean.Speyer.Structure.Penultimate
