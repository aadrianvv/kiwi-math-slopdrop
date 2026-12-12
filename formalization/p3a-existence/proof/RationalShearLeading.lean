import RationalShearStability
import Mathlib.RingTheory.MvPolynomial.Homogeneous
namespace KiwiLean.P3a
open MvPolynomial
open scoped BigOperators

noncomputable def axisSlice {σ : Type*} (u : σ→ℚ) :
    MvPolynomial (Option σ) ℚ →ₐ[ℚ] Polynomial (MvPolynomial σ ℚ) :=
  ((axisShear u).trans (optionEquivLeft ℚ σ)).toAlgHom

def axisSlope {σ : Type*} (u : σ→ℚ) (o : Option σ) : ℚ := o.elim 1 u

theorem axisSlice_X_degree {σ : Type*} (u : σ→ℚ) (hu : ∀ i,u i≠0) (o : Option σ) :
    (axisSlice u (X o)).natDegree=1 := by
  cases o with
  | none =>
    change (optionEquivLeft ℚ σ (axisShearHom u (X none))).natDegree=1
    rw [axisShearHom_none,optionEquivLeft_X_none,Polynomial.natDegree_X]
  | some i =>
    have H : axisSlice u (X (some i)) =
        Polynomial.C (X i)+Polynomial.C (C (u i))*Polynomial.X := by
      change optionEquivLeft ℚ σ (axisShearHom u (X (some i))) = _
      rw [axisShearHom_some,map_add,map_mul,optionEquivLeft_X_some,optionEquivLeft_C,optionEquivLeft_X_none]
    rw [H,Polynomial.natDegree_C_add,Polynomial.natDegree_C_mul_X]
    exact MvPolynomial.C_ne_zero.mpr (hu i)

theorem axisSlice_X_leading {σ : Type*} (u : σ→ℚ) (hu : ∀ i,u i≠0) (o : Option σ) :
    (axisSlice u (X o)).leadingCoeff = C (axisSlope u o) := by
  cases o with
  | none =>
    change (optionEquivLeft ℚ σ (axisShearHom u (X none))).leadingCoeff=C 1
    rw [axisShearHom_none,optionEquivLeft_X_none,Polynomial.leadingCoeff_X,map_one]
  | some i =>
    rw [←Polynomial.coeff_natDegree,axisSlice_X_degree u hu]
    have H : axisSlice u (X (some i)) =
        Polynomial.C (X i)+Polynomial.C (C (u i))*Polynomial.X := by
      change optionEquivLeft ℚ σ (axisShearHom u (X (some i))) = _
      rw [axisShearHom_some,map_add,map_mul,optionEquivLeft_X_some,optionEquivLeft_C,optionEquivLeft_X_none]
    rw [H,Polynomial.coeff_add,Polynomial.coeff_C_mul]
    simp [axisSlope]

theorem axisSlice_monomial_eq {σ : Type*} [Fintype σ] (u : σ→ℚ)
    (a : Option σ→₀ℕ) (c : ℚ) :
    axisSlice u (monomial a c) = Polynomial.C (C c) * ∏ i,(axisSlice u (X i))^a i := by
  classical
  rw [monomial_eq,Finsupp.prod_of_support_subset (s:=Finset.univ) a (Finset.subset_univ _)
    (fun i n => X i^n) (fun _ _ => pow_zero _),map_mul,map_prod]
  simp only [map_pow,algHom_C,Polynomial.algebraMap_apply,MvPolynomial.algebraMap_eq]

theorem axisSlice_monomial_degree {σ : Type*} [Fintype σ] (u : σ→ℚ) (hu : ∀ i,u i≠0)
    (a : Option σ→₀ℕ) (c : ℚ) (hc : c≠0) :
    (axisSlice u (monomial a c)).natDegree=a.degree := by
  have hn (i : Option σ) : axisSlice u (X i) ≠ 0 := by
    intro he
    have H := axisSlice_X_degree u hu i
    rw [he,Polynomial.natDegree_zero] at H
    exact Nat.zero_ne_one H
  rw [axisSlice_monomial_eq]
  rw [Polynomial.natDegree_C_mul (MvPolynomial.C_ne_zero.mpr hc),
    Polynomial.natDegree_prod Finset.univ (fun i : Option σ => (axisSlice u (X i))^a i) (fun i _ => pow_ne_zero _ (hn i)),Finsupp.degree_eq_sum]
  simp only [Polynomial.natDegree_pow,axisSlice_X_degree u hu,mul_one]

theorem axisSlice_monomial_leading {σ : Type*} [Fintype σ] (u : σ→ℚ) (hu : ∀ i,u i≠0)
    (a : Option σ→₀ℕ) (c : ℚ) :
    (axisSlice u (monomial a c)).leadingCoeff =
      C (c*∏ i,axisSlope u i ^ a i) := by
  rw [axisSlice_monomial_eq]
  simp only [
    Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C,Polynomial.leadingCoeff_prod,
    Polynomial.leadingCoeff_pow,axisSlice_X_leading u hu,map_mul,map_prod,map_pow]

/-- At the original total degree, the sheared coefficient is the value
of the top homogeneous part on the selected axis direction. -/
theorem axisSlice_top_coefficient {σ : Type*} [Fintype σ] (u : σ→ℚ) (hu : ∀ i,u i≠0)
    (P : MvPolynomial (Option σ) ℚ) :
    (axisSlice u P).coeff P.totalDegree =
      C (eval (axisSlope u) (homogeneousComponent P.totalDegree P)) := by
  classical
  conv_lhs => congr; rw [P.as_sum]
  rw [map_sum,Polynomial.finsetSum_coeff,homogeneousComponent_apply,map_sum,map_sum]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  have hc : P.coeff a≠0 := mem_support_iff.mp ha
  have hd : a.degree≤P.totalDegree := le_totalDegree ha
  have H := axisSlice_monomial_degree u hu a _ hc
  by_cases he : a.degree=P.totalDegree
  · rw [ite_eq_left he,←he,←H,Polynomial.coeff_natDegree,
      axisSlice_monomial_leading u hu,eval_monomial]
    congr 2
    exact (Finsupp.prod_of_support_subset (s:=Finset.univ) a (Finset.subset_univ _)
      (fun i n => axisSlope u i^n) (fun _ _ => pow_zero _)).symm
  · rw [ite_eq_right he]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [H]
    exact lt_of_le_of_ne hd he

theorem axisSlice_natDegree_le {σ : Type*} [Fintype σ] (u : σ→ℚ) (hu : ∀ i,u i≠0)
    (P : MvPolynomial (Option σ) ℚ) : (axisSlice u P).natDegree≤P.totalDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  conv_lhs => congr; rw [P.as_sum]
  rw [map_sum,Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro a ha
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt]
  rw [axisSlice_monomial_degree u hu a _ (mem_support_iff.mp ha)]
  exact (le_totalDegree ha).trans_lt hn

#print axioms axisSlice_top_coefficient
end KiwiLean.P3a
