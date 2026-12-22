import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! S0004 §4: averaging a nonconstant polynomial over a varying additive
shift preserves its leading coefficient up to the nonzero total mass and
slope power. Formulated for the actual Bochner integral over any finite measure;
coefficient integrability is a separate, explicit requirement for eval/average
interchange. -/
namespace KiwiLean.S0004

open Polynomial MeasureTheory
open scoped Polynomial BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]

lemma shifted_polynomial_natDegree (P : ℝ[X]) (a δ : ℝ) (hd : δ ≠ 0) :
    (P.comp (C a + C δ * X)).natDegree = P.natDegree := by
  rw [natDegree_comp,natDegree_C_add,natDegree_C_mul_X _ hd,mul_one]

lemma shifted_polynomial_topCoeff (P : ℝ[X]) (a δ : ℝ) (hd : δ ≠ 0) :
    (P.comp (C a + C δ * X)).coeff P.natDegree = P.leadingCoeff * δ^P.natDegree := by
  have hdeg : (C a + C δ * X).natDegree = 1 := by
    rw [natDegree_C_add,natDegree_C_mul_X _ hd]
  have hc : (C a + C δ * X).leadingCoeff = δ := by
    rw [← coeff_natDegree,hdeg,coeff_add,coeff_C,coeff_C_mul_X]
    simp
  have H := coeff_comp_degree_mul_degree (p := P) (q := C a + C δ * X) (by omega : (C a + C δ * X).natDegree ≠ 0)
  simpa only [hdeg,mul_one,hc] using H

noncomputable def shiftedAverage (μ : Measure Ω) (P : ℝ[X]) (a : Ω → ℝ) (δ : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (P.natDegree+1), C (∫ ω, (P.comp (C (a ω)+C δ*X)).coeff j ∂μ) * X^j

lemma shiftedAverage_topCoeff (μ : Measure Ω) (P : ℝ[X]) (a : Ω → ℝ)
    (δ : ℝ) (hd : δ ≠ 0) :
    (shiftedAverage μ P a δ).coeff P.natDegree = μ.real Set.univ * (P.leadingCoeff * δ^P.natDegree) := by
  classical
  unfold shiftedAverage
  rw [finsetSum_coeff,Finset.sum_eq_single P.natDegree]
  · simp only [coeff_C_mul_X_pow,eq_self,ite_true,shifted_polynomial_topCoeff P _ δ hd,integral_const,smul_eq_mul]
  · intro j hj hne
    simp [Ne.symm hne]
  · simp

/-- The nonconstancy conclusion does not need any moment estimates beyond the
nonzero mass of the averaging rectangle. -/
theorem shiftedAverage_nonconstant (μ : Measure Ω) (P : ℝ[X]) (a : Ω → ℝ)
    (δ : ℝ) (hd : δ ≠ 0) (hm : μ.real Set.univ ≠ 0) (hp : 0 < P.natDegree) :
    0 < (shiftedAverage μ P a δ).natDegree := by
  have hp0 : P ≠ 0 := by intro h; simp [h] at hp
  have hcoef : (shiftedAverage μ P a δ).coeff P.natDegree ≠ 0 := by
    rw [shiftedAverage_topCoeff μ P a δ hd]
    exact mul_ne_zero hm (mul_ne_zero (leadingCoeff_ne_zero.mpr hp0) (pow_ne_zero _ hd))
  exact hp.trans_le (le_natDegree_of_ne_zero hcoef)

/-- Interchanging the finite polynomial expansion and the integral gives
exactly the averaged shift in the manuscript. -/
theorem eval_shiftedAverage (μ : Measure Ω) (P : ℝ[X]) (a : Ω → ℝ) (δ : ℝ)
    (hd : δ ≠ 0)
    (hint : ∀ j ∈ Finset.range (P.natDegree+1),
      Integrable (fun ω => (P.comp (C (a ω)+C δ*X)).coeff j) μ) (t : ℝ) :
    (shiftedAverage μ P a δ).eval t = ∫ ω, P.eval (a ω + δ*t) ∂μ := by
  have H : ∀ ω, P.eval (a ω + δ*t) = ∑ j ∈ Finset.range (P.natDegree+1),
      (P.comp (C (a ω)+C δ*X)).coeff j * t^j := by
    intro ω
    have H := eval_eq_sum_range' (p := P.comp (C (a ω)+C δ*X))
      (n := P.natDegree+1) (by rw [shifted_polynomial_natDegree P (a ω) δ hd]; omega) t
    simpa [eval_comp] using H
  simp only [shiftedAverage,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  simp_rw [H]
  rw [integral_finsetSum]
  · simp_rw [integral_mul_const]
  · intro j hj
    exact (hint j hj).mul_const _

end KiwiLean.S0004
