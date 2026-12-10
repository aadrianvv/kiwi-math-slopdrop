import KiwiLean.Wave10_3PermanentCoeff
import KiwiLean.Wave10_3Projection
import Mathlib.Algebra.BigOperators.Fin

/-! Wave 10.3: the row process computes the actual matrix permanent. -/
namespace KiwiLean.Wave10_3PermanentLink
open Finset MvPolynomial KiwiLean.Wave10_3SquareZero KiwiLean.Wave10_3Projection
  KiwiLean.Wave10_3PermanentCoeff

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

noncomputable def squarefreeExponent (S : Finset V) : V →₀ ℕ := ∑ i ∈ S, Finsupp.single i 1

omit [Fintype V] in
theorem squarefreeExponent_apply (S : Finset V) (i : V) :
    squarefreeExponent S i = if i ∈ S then 1 else 0 := by
  classical
  unfold squarefreeExponent
  simp only [Finset.sum_apply',Finsupp.single_apply,Finset.sum_ite_eq']

noncomputable def squarefreeCoeff (P : MvPolynomial V R) : Coeff V R :=
  fun S => P.coeff (squarefreeExponent S)

omit [Fintype V] in
theorem squarefreeCoeff_one : squarefreeCoeff (1 : MvPolynomial V R) = constantOne := by
  classical
  funext S
  unfold squarefreeCoeff constantOne
  rw [coeff_one]
  have H : 0 = squarefreeExponent S ↔ S = ∅ := by
    constructor
    · intro h
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have E := congrFun (congrArg DFunLike.coe h) i
      simp [squarefreeExponent_apply,hi] at E
    · intro h
      simp [h,squarefreeExponent]
  simp [H]

omit [Fintype V] in
theorem squarefreeCoeff_X_mul (P : MvPolynomial V R) (i : V) :
    squarefreeCoeff (X i * P) = mulVar (squarefreeCoeff P) i := by
  classical
  funext S
  unfold squarefreeCoeff mulVar
  rw [coeff_X_mul']
  have hi : i ∈ (squarefreeExponent S).support ↔ i ∈ S := by
    simp [Finsupp.mem_support_iff,squarefreeExponent_apply]
  have E : squarefreeExponent S - Finsupp.single i 1 = squarefreeExponent (S.erase i) := by
    ext j
    rw [Finsupp.tsub_apply,Finsupp.single_apply,squarefreeExponent_apply,squarefreeExponent_apply]
    by_cases h : j=i
    · subst j; by_cases hS : i ∈ S <;> simp [hS]
    · simp [h,Ne.symm h,mem_erase]
  simp [hi,E]

noncomputable def linearForm (a : V → R) : MvPolynomial V R :=
  ∑ i, monomial (Finsupp.single i 1) (a i)

theorem squarefreeCoeff_linear_mul (P : MvPolynomial V R) (a : V → R) :
    squarefreeCoeff (linearForm a * P) = mulForm (squarefreeCoeff P) a := by
  funext S
  unfold linearForm mulForm
  simp only [sum_mul, squarefreeCoeff, coeff_sum, Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply sum_congr rfl
  intro i _
  rw [← C_mul_X_eq_monomial,mul_assoc,coeff_C_mul]
  exact congrArg (a i * ·) (congrFun (squarefreeCoeff_X_mul P i) S)

theorem rowProduct_ofFn (n : ℕ) (rows : Fin n → V → R) :
    rowProduct (List.ofFn rows) = squarefreeCoeff (∏ i : Fin n, linearForm (rows i)) := by
  induction n with
  | zero => simp [rowProduct,squarefreeCoeff_one]
  | succ n ih =>
    rw [List.ofFn_succ,Fin.prod_univ_succ]
    simp only [rowProduct,ih,squarefreeCoeff_linear_mul]

/-- For ordered columns indexed by Fin n, the random process's top
coefficient is mathlib's permanent, not a surrogate polynomial. -/
theorem rowProduct_top_eq_permanent {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    rowProduct (List.ofFn (fun j i => M i j)) univ = M.permanent := by
  rw [rowProduct_ofFn]
  exact top_coeff_eq_permanent M

#print axioms rowProduct_top_eq_permanent
end KiwiLean.Wave10_3PermanentLink
