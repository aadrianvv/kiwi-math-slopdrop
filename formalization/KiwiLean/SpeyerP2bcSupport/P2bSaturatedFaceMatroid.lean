module

public import KiwiLean.SpeyerP2bcSupport.P2bZeroFaceStructure

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

variable {E J : Type} [Fintype E] [Fintype J]

/-- Simultaneous rank saturations with one common witness are an exposed
face, so their bases form a matroid with the same ground set. -/
theorem rankSaturated_face_model (W : Matroid E) (cuts : J→Set E)
    (hg : ∀ i,cuts i⊆W.E) (B : Set E) (hB : W.IsBase B)
    (hs : ∀ i,W.IsBasis (B∩cuts i) (cuts i)) :
    ∃ R : Matroid E, R.E=W.E ∧
      ∀ D, R.IsBase D ↔ W.IsBase D ∧ ∀ i,W.IsBasis (D∩cuts i) (cuts i) := by
  classical
  let L : (E→ℝ)→ₗ[ℝ]ℝ := ∑ i, subsetMassLinear (cuts i)
  let s (j : E) := L (directionAxis j)
  let R := maximizingFaceMatroid W s
  refine ⟨R,rfl,fun D=>?_⟩
  have H (U : Set E) : L (baseVector U)=∑ i, (zCard (U∩cuts i):ℝ) := by
    change (∑ i, subsetMassLinear (cuts i)) (baseVector U)=_
    rw [LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _=>subsetMass_baseVector _ _
  have ge (D : Set E) (hD : W.IsBase D) (i : J) : zCard (D∩cuts i)≤zRank W (cuts i) := by
    have h := zRank_mono W (inter_subset_right : D∩cuts i⊆cuts i)
    rwa [zRank_eq_zCard_of_basis (hD.indep.inter_right _).isBasis_self] at h
  have Hb : L (baseVector B)=∑ i, (zRank W (cuts i):ℝ) := by
    rw [H]
    exact Finset.sum_congr rfl fun i _=>congrArg (fun x : ℤ=>(x:ℝ)) (zRank_eq_zCard_of_basis (hs i)).symm
  have maxB (D : Set E) (hD : W.IsBase D) : L (baseVector D)≤L (baseVector B) := by
    rw [H,Hb]
    exact Finset.sum_le_sum fun i _=>by exact_mod_cast ge D hD i
  rw [←baseVector_mem_polytope_iff,maximizingFaceMatroid_polytope W L _ B hB maxB,
    baseVector_mem_polytope_iff,H,Hb]
  constructor
  · intro ⟨hD,h⟩
    refine ⟨hD,fun i=>?_⟩
    have eq : ∑ i, ((zRank W (cuts i):ℝ)-zCard (D∩cuts i))=0 := by
      rw [Finset.sum_sub_distrib,h,sub_self]
    have K := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i∈Finset.univ)=>
      sub_nonneg.mpr (by exact_mod_cast ge D hD i))).mp eq i (Finset.mem_univ _)
    have E' : zRank W (cuts i)=zCard (D∩cuts i) := by exact_mod_cast sub_eq_zero.mp K
    exact basis_of_indep_card_eq (hD.indep.inter_right _) inter_subset_right (hg _) E'.symm
  · rintro ⟨hD,hsat⟩
    exact ⟨hD,Finset.sum_congr rfl fun i _=>congrArg (fun x : ℤ=>(x:ℝ)) (zRank_eq_zCard_of_basis (hsat i)).symm⟩

#print axioms rankSaturated_face_model
end KiwiLean.Speyer.Structure.Penultimate
