module

public import KiwiLean.SpeyerP2bcSupport.P2bZeroFaceTop

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

theorem connected_basePolytope_intrinsic_rank_strict (M : Matroid E) (hM : CircuitConnected M)
    {x : E→ℝ} (hx : x∈intrinsicInterior ℝ (matroidBasePolytope M))
    {A : Set E} (hA : A⊆M.E) (hane : A.Nonempty) (hbne : (M.E\A).Nonempty) :
    subsetMass x A<zRank M A := by
  let S := matroidBasePolytope M
  let L := (subsetMassLinear A).toContinuousLinearMap
  have h := basePolytope_rank_bounds (intrinsicInterior_subset hx) A
  refine lt_of_le_of_ne h ?_
  intro eq
  have ex : ∃ B, M.IsBase B ∧ zCard (B∩A)<zRank M A := by
    by_contra hn
    have H (B : Set E) (hB : M.IsBase B) : zCard (B∩A)=zRank M A := by
      have K := indep_card_le_rank (hB.indep.inter_right A) inter_subset_right
      exact le_antisymm K (le_of_not_gt (fun h=>hn ⟨B,hB,h⟩))
    exact ((rankConnected_iff_circuitConnected M).mpr hM) _ _
      (rankSplit_of_constant_base_inter M hA hane hbne H)
  obtain ⟨B,hB,he⟩ := ex
  have b : baseVector B ∈ S := subset_convexHull ℝ _ ⟨B,hB,rfl⟩
  have hb : L (baseVector B) ≠ zRank M A := by
    change subsetMass (baseVector B) A ≠ _
    rw [subsetMass_baseVector]
    exact (by exact_mod_cast he : (zCard (B∩A):ℝ)<zRank M A).ne
  obtain ⟨y,hy,hyp⟩ := (intrinsic_chamber_cross_of_contact S L (zRank M A) hx eq
    (subset_affineSpan ℝ _ b) hb).2
  exact (not_lt_of_ge (basePolytope_rank_bounds (intrinsicInterior_subset hy) A)) hyp

theorem basePolytope_mass_const_of_bases (M : Matroid E) {x : E→ℝ}
    (hx : x∈matroidBasePolytope M) (A : Set E) (r : ℤ)
    (hconst : ∀ B,M.IsBase B → zCard (B∩A)=r) :
    subsetMass x A=r := by
  classical
  obtain ⟨I,_,w,v,_,sw,hv,eq⟩ := mem_convexHull_iff_exists_fintype.mp hx
  have H (i : I) : subsetMass (v i) A=r := by
    obtain ⟨B,hB,e⟩ := hv i
    rw [←e,subsetMass_baseVector,hconst B hB]
  rw [←eq]
  calc
    _ = ∑ i,w i*subsetMass (v i) A := by
      unfold subsetMass
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i∈A <;> simp [h]
    _ = _ := by simp only [H,←Finset.sum_mul,sw,one_mul]

theorem interior_cell_constant_rank_defect (P Q : Matroid E) (hP : CircuitConnected P)
    {x : E→ℝ} (hx : x∈intrinsicInterior ℝ (matroidBasePolytope P))
    (hQ : x∈matroidBasePolytope Q) {A : Set E} (hA : A⊆P.E) (hane : A.Nonempty)
    (hbne : (P.E\A).Nonempty)
    (hconst : ∀ B,Q.IsBase B → Q.IsBasis (B∩A) A) :
    zRank Q A<zRank P A := by
  classical
  have H := connected_basePolytope_intrinsic_rank_strict P hP hx hA hane hbne
  obtain ⟨I,_,w,v,_,sw,hv,eq⟩ := mem_convexHull_iff_exists_fintype.mp hQ
  have local_eq (i : I) : subsetMass (v i) A=zRank Q A := by
    obtain ⟨B,hB,e⟩ := hv i
    rw [←e,subsetMass_baseVector,zRank_eq_zCard_of_basis (hconst B hB)]
  have sum_eq : subsetMass x A=zRank Q A := by
    rw [←eq]
    calc
      _ = ∑ i,w i*subsetMass (v i) A := by
        unfold subsetMass
        simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i∈A <;> simp [h]
      _ = _ := by simp only [local_eq,←Finset.sum_mul,sw,one_mul]
  rw [sum_eq] at H
  exact_mod_cast H

#print axioms interior_cell_constant_rank_defect
#print axioms connected_basePolytope_intrinsic_rank_strict
end KiwiLean.Speyer.Structure.Penultimate
