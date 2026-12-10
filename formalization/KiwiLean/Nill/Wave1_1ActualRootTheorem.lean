import KiwiLean.Nill.Wave1_1ActualAsymptotic
import KiwiLean.Nill.Wave1_1RootStability

open Set MeasureTheory Polynomial
open scoped Pointwise InnerProductSpace Polynomial
namespace KiwiLean.Wave1_1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem actualLocalEhrhart_coeff_zero_finite_hull {I : Type*} [Fintype I] [Nonempty I]
    (v : I → E) (hs : vectorSpan ℝ (convexHull ℝ (range v)) = ⊤)
    [Fintype (exposedFaceSet (convexHull ℝ (range v)))] {K : Type*} (A : Module.Basis K ℝ E) :
    (actualLocalEhrhart A (convexHull ℝ (range v))).coeff 0 = 0 := by
  classical
  let P := convexHull ℝ (range v)
  have hP : IsCompact P := (finite_range v).isCompact_convexHull ℝ
  have hn : P.Nonempty := (range_nonempty v).mono (subset_convexHull ℝ _)
  obtain ⟨I,_,l,b,he,_⟩ := exists_finite_facet_presentation v hs
  have he' : P = halfspacePolytope l b := he
  have H (S : Set E) (hc : S = halfspacePolytope l b)
      (hk : IsCompact S) (hnS : S.Nonempty) [Fintype (exposedFaceSet S)] :
      (actualLocalEhrhart A S).coeff 0 = 0 := by
    subst S
    exact actualLocalEhrhart_coeff_zero l b hk.isBounded.exists_norm_le hnS A
  exact H P he' hP hn


private theorem scalar_normalization_roots (V : ℝ) (hV : 0 < V) (p : ℝ[X]) :
    (Polynomial.C V⁻¹ * p).roots = p.roots := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [Polynomial.roots_mul (mul_ne_zero (C_ne_zero.mpr (inv_ne_zero hV.ne')) hp),roots_C,zero_add]

section Inner
variable {R J : Type*} [NormedAddCommGroup R] [InnerProductSpace ℝ R] [FiniteDimensional ℝ R]
  [MeasurableSpace R] [BorelSpace R] [Fintype J] [Nonempty J]

/-- Nill's large-width local Ehrhart conjecture for arbitrary lattice
polytopes, with a threshold depending only on the ambient dimension. -/
theorem local_ehrhart_real_roots_large_width (d : ℕ) :
    ∃ W > (0:ℝ), ∀ (_b : OrthonormalBasis (Fin (d+1)) ℝ R)
      (A : Module.Basis (Fin (d+1)) ℝ R) (v : J → R)
      (_hA : ∀ j, v j ∈ Submodule.span ℤ (range A))
      (_hs : vectorSpan ℝ (convexHull ℝ (range v)) = ⊤)
      [Fintype (exposedFaceSet (convexHull ℝ (range v)))],
    (∀ u ∈ integerDual (Submodule.span ℤ (range A)).toAddSubgroup, u ≠ 0 →
      ∃ y ∈ convexHull ℝ (range v), ∃ z ∈ convexHull ℝ (range v), W ≤ ⟪u,y-z⟫_ℝ) →
    let p := actualLocalEhrhart A (convexHull ℝ (range v))
    (∀ j, 0 < j → j ≤ d+1 → 0 < p.coeff j) ∧
      p.roots.card = d+1 ∧ p.roots.Nodup ∧ 0 ∈ p.roots ∧ ∀ x ∈ p.roots, x ≤ 0 := by
  classical
  let m := d+1
  let K := polytopeCountConstant m m
  let C := W1_1_local_error_constant m
  obtain ⟨δ,hδ,H⟩ := eulerian_stability m (by dsimp [m]; omega)
  let W := max (1+max K 0) ((max C 0+1)/δ)
  have hW : 0 < W := by
    apply lt_of_lt_of_le _ (le_max_left _ _)
    linarith [le_max_right K 0]
  have hK : K ≤ W := by
    have H := (le_max_left K 0).trans (show max K 0 ≤ 1+max K 0 by linarith)
    exact H.trans (le_max_left _ _)
  have hC : C/W < δ := by
    apply (div_lt_iff₀ hW).mpr
    have H := (div_le_iff₀ hδ).mp (le_max_right (1+max K 0) ((max C 0+1)/δ))
    linarith [le_max_left C 0]
  refine ⟨W,hW,?_⟩
  intro b A v hA hs _ hwidth
  let P := convexHull ℝ (range v)
  let p := actualLocalEhrhart A P
  let V := relativeLatticeVolume A P
  let q := Polynomial.C V⁻¹ * p
  have hq : q = Polynomial.C V⁻¹ * p := rfl
  have hV : 0 < V := relativeLatticeVolume_pos A v hs
  have hr : exposedFaceRank P = m+1 := by
    have hn : P.Nonempty := (range_nonempty v).mono (subset_convexHull ℝ _)
    have hp : vectorSpan ℝ P = ⊤ := hs
    rw [exposedFaceRank,ite_eq_left hn,hp,finrank_top,Module.finrank_eq_card_basis A,Fintype.card_fin]
  have hD := actualLocalEhrhart_degree A P
  rw [hr,Nat.add_sub_cancel] at hD
  have hqd : q.natDegree ≤ m := (natDegree_C_mul_le ..).trans hD
  have hzero : p.coeff 0 = 0 := actualLocalEhrhart_coeff_zero_finite_hull v hs A
  have hq0 : q.coeff 0 = 0 := by rw [hq,coeff_C_mul,hzero,mul_zero]
  have herr := actual_local_ehrhart_width_asymptotic b A v hA hs hW hK hwidth
  have hclose (j : ℕ) (hj : j ≤ m) : |q.coeff j - (shiftedEulerian m).coeff j| < δ := by
    rw [hq,coeff_C_mul,mul_comm,← div_eq_mul_inv]
    exact (herr j hj).trans_lt hC
  obtain ⟨hcoeff,hrc,hrn,hr0,hrs⟩ := H q hqd hq0 hclose
  rw [hq,scalar_normalization_roots V hV p] at hrc hrn hr0 hrs
  refine ⟨?_,hrc,hrn,hr0,hrs⟩
  intro j hj hj'
  have h := hcoeff j hj hj'
  rw [hq,coeff_C_mul] at h
  exact pos_of_mul_pos_right h (inv_nonneg.mpr hV.le)

#print axioms local_ehrhart_real_roots_large_width
end Inner
end KiwiLean.Wave1_1
