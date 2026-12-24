module

public import KiwiLean.SpeyerP2bcSupport.P2bCapSeriesRegion

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

theorem basePolytope_rank_bounds {E : Type*} [Fintype E] {N : Matroid E} {x : E→ℝ}
    (hx : x∈matroidBasePolytope N) (F : Set E) :
    subsetMass x F ≤ zRank N F := by
  classical
  obtain ⟨I,_,w,v,hw,sw,hv,eq⟩ := mem_convexHull_iff_exists_fintype.mp hx
  have H (i : I) : subsetMass (v i) F≤zRank N F := by
    obtain ⟨B,hB,e⟩ := hv i
    rw [←e,subsetMass_baseVector]
    have K := zRank_mono N (inter_subset_right : B∩F⊆F)
    rw [zRank_eq_zCard_of_basis (hB.indep.inter_right F).isBasis_self] at K
    exact_mod_cast K
  have L : subsetMass (∑ i,w i • v i) F=∑ i,w i*subsetMass (v i) F := by
    unfold subsetMass
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i∈F <;> simp [h]
  rw [←eq,L]
  calc
    _ ≤ ∑ i,w i*(zRank N F:ℝ) :=
      Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (H i) (hw i)
    _ = _ := by rw [←Finset.sum_mul,sw,one_mul]

/-- Inside the old-rank and free-extension constraints, the zero cell of
the violation height is exactly the base polytope of the marked matroid. -/
theorem zeroCapRegion_iff_specialized_polytope {E : Type*} [Fintype E]
    (N : Matroid E) (C : Set E→Prop) (cut : ModularCutAxioms (zRank N) C)
    (x : E→ℝ) (p : ℝ) (hAll : C (univ : Set E))
    (hr : ∀ F, subsetMass x F≤zRank N F) (hp : p≤1)
    (ht : subsetMass x univ+p=zRank N univ) :
    (∀ F, C F → capValue (zRank N) (subsetMass x) p F≤0) ↔
      withMarkCoordinate x p∈matroidBasePolytope (capMarkMatroid N C cut) := by
  classical
  constructor
  · intro h
    apply finite_rank_region_mem_base_polytope _ (capMarkMatroid_ground _ _ _) _
    · intro U
      rw [subsetMass_withMarkCoordinate,capMarkMatroid_rank,markedRank]
      by_cases hn : none∈U
      · by_cases hc : C (Option.some ⁻¹' U)
        · simp only [hn,hc,ite_true,not_true_eq_false,and_false,ite_false,add_zero]
          have H := h _ hc
          unfold capValue at H
          linarith
        · simp only [hn,hc,ite_true,not_false_eq_true,and_self,Int.cast_add,Int.cast_one]
          linarith [hr (Option.some ⁻¹' U)]
      · simpa [hn] using hr (Option.some ⁻¹' U)
    · rw [subsetMass_withMarkCoordinate,capMarkMatroid_rank,markedRank]
      simpa [hAll] using ht
  · intro h F hF
    have H := basePolytope_rank_bounds h (insert none (Option.some '' F))
    have ep : Option.some ⁻¹' (insert none (Option.some '' F))=F := by ext i; simp
    rw [subsetMass_withMarkCoordinate,capMarkMatroid_rank,markedRank,ep] at H
    simp [hF] at H
    unfold capValue
    linarith

#print axioms zeroCapRegion_iff_specialized_polytope
end KiwiLean.Speyer.Structure.Penultimate
