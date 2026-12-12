module

public import KiwiLean.SpeyerP2bcSupport.P2bActiveFaceModel

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

theorem basePolytope_coordinate_le_one (M : Matroid E) {x : E→ℝ}
    (hx : x∈matroidBasePolytope M) (i : E) : x i≤1 := by
  classical
  have H := basePolytope_rank_bounds hx {i}
  have K : zRank M ({i}:Set E)≤1 := by
    simpa [zCard] using (matroid_zRank_finite_axioms M).card_le ({i}:Set E)
  have he : subsetMass x {i}=x i := by
    unfold subsetMass
    simp [eq_comm]
  rw [he] at H
  exact H.trans (by exact_mod_cast K)

theorem cleanPolytope_intrinsic_coord (M : Matroid E) (hg : M.E=univ) (hc : cleanGround M)
    {x : E→ℝ} (hx : x∈intrinsicInterior ℝ (matroidBasePolytope M)) (i : E) :
    0<x i ∧ x i<1 := by
  let S := matroidBasePolytope M
  let L : (E→ℝ)→L[ℝ]ℝ := ContinuousLinearMap.proj i
  have h := hc i (hg ▸ mem_univ i)
  obtain ⟨B,hB,hi⟩ := h.1.exists_mem_isBase
  obtain ⟨D,hD,ni⟩ := exists_base_avoiding h.2
  have Bm : baseVector B ∈ S := subset_convexHull ℝ _ ⟨B,hB,rfl⟩
  have Dm : baseVector D ∈ S := subset_convexHull ℝ _ ⟨D,hD,rfl⟩
  have hX := intrinsicInterior_subset hx
  refine ⟨lt_of_le_of_ne (basePolytope_coordinate_nonneg hX i) ?_,
          lt_of_le_of_ne (basePolytope_coordinate_le_one M hX i) ?_⟩
  · intro eq
    have H := (intrinsic_chamber_cross_of_contact S L 0 hx eq.symm
      (subset_affineSpan ℝ _ Bm) (show L (baseVector B)≠0 by change baseVector B i≠0; simp [baseVector,hi])).1
    obtain ⟨q,hq,hqn⟩ := H
    exact (not_lt_of_ge (basePolytope_coordinate_nonneg (intrinsicInterior_subset hq) i)) hqn
  · intro eq
    have H := (intrinsic_chamber_cross_of_contact S L 1 hx eq
      (subset_affineSpan ℝ _ Dm) (show L (baseVector D)≠1 by change baseVector D i≠1; simp [baseVector,ni])).2
    obtain ⟨q,hq,hqp⟩ := H
    exact (not_lt_of_ge (basePolytope_coordinate_le_one M (intrinsicInterior_subset hq) i)) hqp

omit [Fintype E] in
theorem cleanPolytope_of_strict_coord (M : Matroid E) {x : E→ℝ}
    (hx : x∈matroidBasePolytope M) (h : ∀ i,0<x i ∧ x i<1) : cleanGround M := by
  classical
  intro i hi
  obtain ⟨I,_,w,v,_,sw,hv,eq⟩ := mem_convexHull_iff_exists_fintype.mp hx
  constructor
  · by_contra hn
    have hz (t : I) : v t i=0 := by
      obtain ⟨B,hB,e⟩ := hv t
      rw [←e]
      have hB0 : i∉B := fun he=>hn (hB.indep.isNonloop_of_mem he)
      simp [baseVector,hB0]
    have he : x i=0 := by rw [←eq]; simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hz]
    linarith [(h i).1]
  · intro hc
    have hz (t : I) : v t i=1 := by
      obtain ⟨B,hB,e⟩ := hv t
      rw [←e]
      simp [baseVector,hc.mem_of_isBase hB]
    have he : x i=1 := by rw [←eq]; simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hz] using sw
    linarith [(h i).2]

#print axioms cleanPolytope_intrinsic_coord
#print axioms cleanPolytope_of_strict_coord
end KiwiLean.Speyer.Structure.Penultimate
