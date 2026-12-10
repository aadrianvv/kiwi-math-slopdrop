import KiwiLean.Nill.Wave1_1ActualToric
import KiwiLean.Nill.Wave1_1IntrinsicEhrhart
import Mathlib.RingTheory.PowerSeries.Trunc

open Set Polynomial
open scoped Pointwise PowerSeries Polynomial
namespace KiwiLean.Wave1_1

variable {E I K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def actualDualToricPolynomial (P : Set E) [Fintype (exposedFaceSet P)]
    (F : exposedFaceSet P) : ℝ[X] :=
  PowerSeries.trunc (max 1 (dualFaceRank P F)) (PowerSeries.mk (actualDualToricCoeff P F))

theorem actualDualToricPolynomial_coeff (P : Set E) [Fintype (exposedFaceSet P)]
    (F : exposedFaceSet P) (j : ℕ) :
    (actualDualToricPolynomial P F).coeff j = actualDualToricCoeff P F j := by
  unfold actualDualToricPolynomial
  rw [PowerSeries.coeff_trunc,PowerSeries.coeff_mk]
  split
  · rfl
  rename_i H
  unfold actualDualToricCoeff
  rw [KiwiLean.Wave1_1Toric.toricCoeff]
  have hj : 0 < j := by omega
  have hc : ¬ 2 * j < dualFaceRank P F := by omega
  by_cases h : dualFaceRank P F = 0
  · rw [ite_eq_left h,ite_eq_right hj.ne']
  · rw [ite_eq_right h,ite_eq_right hc]

theorem actualDualToricPolynomial_degree (P : Set E) [Fintype (exposedFaceSet P)]
    (F : exposedFaceSet P) :
    (actualDualToricPolynomial P F).natDegree ≤ (dualFaceRank P F)-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  unfold actualDualToricPolynomial
  rw [PowerSeries.coeff_trunc]
  rw [ite_eq_right (by omega)]

omit [FiniteDimensional ℝ E] in
noncomputable def ordinaryNumerator (A : Module.Basis K ℝ E) (F : Set E) : ℝ[X] :=
  open Classical in
  if F.Nonempty then PowerSeries.trunc (exposedFaceRank F)
    (countSeries A F * (1-PowerSeries.X)^(exposedFaceRank F)) else 1

omit [FiniteDimensional ℝ E] in
theorem ordinaryNumerator_coeff_zero (A : Module.Basis K ℝ E) (F : Set E) :
    (ordinaryNumerator A F).coeff 0 = 1 := by
  classical
  by_cases hn : F.Nonempty
  · have hr : 0 < exposedFaceRank F := by simp [exposedFaceRank,hn]
    rw [ordinaryNumerator,ite_eq_left hn,PowerSeries.coeff_trunc,ite_eq_left hr]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [map_mul,map_pow,map_sub,map_one,PowerSeries.constantCoeff_X,sub_zero,one_pow,mul_one]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [countSeries,PowerSeries.coeff_mk]
    simp only [Nat.cast_zero,zero_smul_set hn]
    let L := Submodule.span ℤ (range A)
    let S := {x : L // (x:E) ∈ ({0} : Set E)}
    have : Unique S := ⟨⟨⟨0,rfl⟩⟩,fun x => Subtype.ext (Subtype.ext x.property)⟩
    change (Nat.card S : ℝ) = 1
    simp
  · simp [ordinaryNumerator,hn]

omit [FiniteDimensional ℝ E] in
theorem ordinaryNumerator_degree (A : Module.Basis K ℝ E) (F : Set E) :
    (ordinaryNumerator A F).natDegree ≤ exposedFaceRank F - 1 := by
  classical
  unfold ordinaryNumerator
  split
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [PowerSeries.coeff_trunc,ite_eq_right (by omega)]
  · simp

/-- The actual local Ehrhart face sum with the dual toric interval
polynomial and the ordinary numerators of all faces. -/
noncomputable def actualLocalEhrhart (A : Module.Basis K ℝ E) (P : Set E)
    [Fintype (exposedFaceSet P)] : ℝ[X] :=
  ∑ F : exposedFaceSet P, (-1 : ℝ[X])^(dualFaceRank P F) *
    ordinaryNumerator A (F:Set E) * actualDualToricPolynomial P F

theorem actualLocalEhrhart_degree (A : Module.Basis K ℝ E) (P : Set E)
    [Fintype (exposedFaceSet P)] :
    (actualLocalEhrhart A P).natDegree ≤ exposedFaceRank P - 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  unfold actualLocalEhrhart
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro F _
  apply coeff_eq_zero_of_natDegree_lt
  have hG := actualDualToricPolynomial_degree P F
  have hF := ordinaryNumerator_degree A (F:Set E)
  have hT := exposedFaceRank_le_top F.property
  have H₁ := natDegree_mul_le (p := (-1 : ℝ[X])^(dualFaceRank P F))
    (q := ordinaryNumerator A (F:Set E))
  have H₂ := natDegree_mul_le (p := (-1 : ℝ[X])^(dualFaceRank P F) * ordinaryNumerator A (F:Set E))
    (q := actualDualToricPolynomial P F)
  simp only [natDegree_pow,natDegree_neg,natDegree_one,mul_zero,zero_add] at H₁
  unfold dualFaceRank at hG
  omega

#print axioms actualLocalEhrhart_degree
#print axioms ordinaryNumerator_coeff_zero
end KiwiLean.Wave1_1
