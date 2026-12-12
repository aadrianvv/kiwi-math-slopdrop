module

public import KiwiLean.SpeyerP2bcSupport.P2bOptimalFaceHull

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators
variable {E J : Type} [Fintype E] [Fintype J]

theorem closedActiveFace_model_of_anchor (P : Set (E→ℝ)) (cut : J→HyperCut (E→ℝ))
    {A : Set J} {a : J} (ha : a∈A) (hne : (closedActiveFace P cut A).Nonempty)
    (M : Matroid E)
    (hQ : matroidBasePolytope M=closedActiveFace P cut {a}) :
    ∃ Q : Matroid E, Q.E=M.E ∧ matroidBasePolytope Q=closedActiveFace P cut A := by
  classical
  let f (j : J) : (E→ℝ)→ₗ[ℝ]ℝ := ((cut j).1-(cut a).1).toLinearMap
  let c (j : J) : ℝ := (cut j).2-(cut a).2
  let I := A.toFinite.toFinset
  let L : (E→ℝ)→ₗ[ℝ]ℝ := ∑ j∈I,f j
  let C : ℝ := ∑ j∈I,c j
  have d (x : E→ℝ) (hx : x∈matroidBasePolytope M) : ∀ j,f j x≤c j := by
    rw [hQ] at hx
    intro j
    have H := hx.2 (mem_singleton a) j
    change (cut j).1 x-(cut a).1 x≤_
    linarith
  have hL (x : E→ℝ) (hx : x∈matroidBasePolytope M) : L x≤C := by
    change (∑ j∈I,f j) x≤_
    rw [LinearMap.sum_apply]
    exact Finset.sum_le_sum fun j _=>d x hx j
  have hl (x : E→ℝ) (hx : x∈matroidBasePolytope M) :
      L x=C ↔ x∈closedActiveFace P cut A := by
    have hx' := hQ ▸ hx
    rw [show L x=∑ j∈I,f j x from LinearMap.sum_apply _ _ _]
    constructor
    · intro he
      have ez : ∑ j∈I,(c j-f j x)=0 := by rw [Finset.sum_sub_distrib,he]; simp [C]
      have K := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j∈I)=>sub_nonneg.mpr (d x hx j))).mp ez
      refine ⟨hx'.1,?_⟩
      intro j hj k
      have e := K j ((Set.Finite.mem_toFinset _).mpr hj)
      have hd := hx'.2 (mem_singleton a) k
      change (cut j).2-(cut a).2-((cut j).1 x-(cut a).1 x)=0 at e
      linarith
    · intro H
      apply Finset.sum_congr rfl
      intro j hj
      have J := H.2 ((Set.Finite.mem_toFinset _).mp hj) a
      have K := d x hx j
      change (cut j).1 x-(cut a).1 x≤_ at K
      change (cut j).1 x-(cut a).1 x=(cut j).2-(cut a).2
      linarith
  let s (i : E) := L (directionAxis i)
  have fB (D : Set E) : L (baseVector D)=baseScore s D := by
    have H : baseVector D = ∑ i∈(Set.toFinite D).toFinset,directionAxis i := by
      funext j
      rw [Finset.sum_apply]
      by_cases hj : j∈D
      · rw [Finset.sum_eq_single j]
        · simp [baseVector,hj,directionAxis]
        · intro i _ h; simp [directionAxis,Ne.symm h]
        · simp [hj]
      · simp only [baseVector,hj,ite_false]
        symm
        apply Finset.sum_eq_zero
        intro i hi
        have h : j≠i := fun e=>hj (e.symm ▸ (Set.Finite.mem_toFinset _).mp hi)
        simp [directionAxis,h]
    conv_lhs => rw [H,map_sum]
    rfl
  obtain ⟨B,hB,hm⟩ := optimal_base_exists M s
  have maxB (D : Set E) (hD : M.IsBase D) : L (baseVector D)≤L (baseVector B) := by
    simpa only [fB] using hm D hD
  have opt : L (baseVector B)=C := by
    obtain ⟨x,hx⟩ := hne
    have hxm : x∈matroidBasePolytope M := by rw [hQ]; exact ⟨hx.1,singleton_subset_iff.mpr (hx.2 ha)⟩
    have he := (hl x hxm).mpr hx
    obtain ⟨W,_,w,u,hw,sw,hu,eq⟩ := mem_convexHull_iff_exists_fintype.mp hxm
    have hbnd (i : W) : L (u i)≤L (baseVector B) := by
      obtain ⟨D,hD,e⟩ := hu i
      exact e ▸ maxB D hD
    refine le_antisymm (hL _ (subset_convexHull ℝ _ ⟨B,hB,rfl⟩)) ?_
    rw [←he,←eq,map_sum]
    simp only [map_smul,smul_eq_mul]
    exact (Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (hbnd i) (hw i)).trans_eq
      (by rw [←Finset.sum_mul,sw,one_mul])
  refine ⟨maximizingFaceMatroid M s,rfl,?_⟩
  ext x
  rw [maximizingFaceMatroid_polytope M L x B hB maxB,opt]
  exact ⟨fun h=>(hl x h.1).mp h.2,fun h=>by
    have hh : x∈matroidBasePolytope M := by rw [hQ]; exact ⟨h.1,singleton_subset_iff.mpr (h.2 ha)⟩
    exact ⟨hh,(hl x hh).mpr h⟩⟩

#print axioms closedActiveFace_model_of_anchor
end KiwiLean.Speyer.Structure.Penultimate
