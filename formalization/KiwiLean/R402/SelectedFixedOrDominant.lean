import KiwiLean.R402.FixedEquationAnnihilator
import KiwiLean.R402.RationalBinaryEquation

/-!
# R402 §3–5: the actual selected binary chart and its fixed/dominant split

Turn the real selected monomial coordinates into their ordinary
[1:t] polynomial. A degree drop at infinity is handled over the
original coordinates: pad the fixed equation by the exact extra power
of U₀, which reads as 1 on this affine chart. Thus neither a generic
coordinate-change assumption nor a lost infinity factor is hidden in
the affine dehomogenization. The original binary kernel selection now
gives either an actual dominant irreducible factor or an actual fixed
ambient form in J of the original binary degree.
-/

set_option autoImplicit false

namespace KiwiLean.R402.SelectedFixedOrDominant

open MvPolynomial Module Finset
open R401.ApolarTrace R401.ApolarAlgebra R401.ApolarMonomialMatrix R401.ColexRealizationShadow
open GraphBinaryRestriction ApolarChartFamily GrassmannianSquareZero PolynomialOpenSpan
open SquareZeroHilbertBudget FixedEquationSpecialization FixedProjectiveEquation
open FixedEquationAnnihilator FixedSurfaceLineTrace FixedSurfaceLineQuotient
open GenericChartRoot GenericPoweredFactors DominantRootDifferential GenericBinaryOrder RationalBinaryEquation
open HyperplaneSequence
open scoped BigOperators Polynomial

noncomputable section

variable {K : Type*} [Field K]

/-- The ordinary polynomial of the selected homogeneous monomial coordinates. -/
def selectedPolynomial {b : ℕ} (R : Exponent (Fin 2) b → ChartCoeffs K) : (ChartCoeffs K)[X] :=
  ∑ a, Polynomial.monomial (a.val 1) (R a)

private theorem selected_basis_read {b : ℕ} (a : Exponent (Fin 2) b) :
    dehom ((homogeneousBasis (K := K) b a).val) = Polynomial.X ^ a.val 1 := by
  rw [homogeneousBasis_apply, dehom, aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp

theorem selectedPolynomial_specialize {b : ℕ}
    (R : Exponent (Fin 2) b → ChartCoeffs K) (x : Chart → K) :
    (selectedPolynomial R).map (MvPolynomial.eval x) = dehom (equationAt b R x).val := by
  let read := (dehom (K := K)).toLinearMap.domRestrict (H (Fin 2) K b)
  change (selectedPolynomial R).map (MvPolynomial.eval x) = read (equationAt b R x)
  rw [equationAt, Basis.equivFun_symm_apply, map_sum]
  change Polynomial.mapRingHom (MvPolynomial.eval x) (∑ a, Polynomial.monomial (a.val 1) (R a)) = _
  simp only [map_sum, map_smul]
  apply sum_congr rfl
  intro a _
  change (Polynomial.monomial (a.val 1) (R a)).map (MvPolynomial.eval x) =
    MvPolynomial.eval x (R a) • dehom (homogeneousBasis b a).val
  rw [Polynomial.map_monomial, selected_basis_read a, Algebra.smul_def, Polynomial.algebraMap_eq,
    Polynomial.C_mul_X_pow_eq_monomial]

theorem selectedPolynomial_degree_le {b : ℕ} (R : Exponent (Fin 2) b → ChartCoeffs K) :
    (selectedPolynomial R).natDegree ≤ b := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro a _
  have bound : a.val 1 ≤ ∑ i, a.val i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
  exact (Polynomial.natDegree_monomial_le (R a)).trans (bound.trans_eq a.property)

theorem selectedPolynomial_ne {b : ℕ} (R : Exponent (Fin 2) b → ChartCoeffs K) (x : Chart → K)
    (nonzero : equationAt b R x ≠ 0) : selectedPolynomial R ≠ 0 := by
  intro zero
  apply nonzero
  apply dehom_injective_grade b
  change dehom (equationAt b R x).val = dehom (0 : MvPolynomial (Fin 2) K)
  rw [← selectedPolynomial_specialize R x, zero, Polynomial.map_zero, map_zero]

private theorem read_ne_at_zero_degree {b : ℕ} (P : H ProjectiveVars K b)
    (zero : b = 0) (P_ne : P.val ≠ 0) : projectiveRead P.val ≠ 0 := by
  subst b
  have constant : P.val = MvPolynomial.C (P.val.coeff 0) := by
    rw [← homogeneousComponent_zero, homogeneousComponent_eq_self P.property]
  have coeff_ne : P.val.coeff 0 ≠ 0 := fun z => P_ne (by rw [constant, z, map_zero])
  rw [constant, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  exact (algebraMap K (ChartCoeffs K)[X]).injective.ne (show P.val.coeff 0 ≠ 0 from coeff_ne)
    |> fun h => by simpa only [map_zero] using h

/-- An affine degree drop corresponds to an actual power of the omitted
homogenizer. Padding restores the original binary degree without changing
the complete affine read, and handles even an affine constant. -/
theorem exists_padded_fixed_chart {b : ℕ} {p : (ChartCoeffs K)[X]}
    (p_ne : p ≠ 0) (fits : p.natDegree ≤ b) (prior : ChartCoeffs K) (prior_ne : prior ≠ 0)
    (nonDominant : ∀ i : ↥(factorSupport (monicFraction p)),
      ¬ Function.Injective (((value i.val).comp toChart).comp (rename pointIndex))) :
    ∃ (P : H ProjectiveVars K b) (opened : ChartCoeffs K), P.val ≠ 0 ∧ opened ≠ 0 ∧
      ∀ x : Chart → K, MvPolynomial.eval x opened ≠ 0 →
        MvPolynomial.eval x prior ≠ 0 ∧ MvPolynomial.eval x p.leadingCoeff ≠ 0 ∧
        ∀ U : H (Fin 2) K b, dehom U.val = p.map (MvPolynomial.eval x) →
          ∃ a : K, a ≠ 0 ∧ restrictDegree x b P = a • U := by
  obtain ⟨P₀, P₀_ne, degree, cross⟩ := exists_fixed_chart_equation p_ne nonDominant
  let P : H ProjectiveVars K b := ⟨P₀.val * MvPolynomial.X (Sum.inl 0) ^ (b - p.natDegree), by
    have homogeneous := (show P₀.val.IsHomogeneous p.natDegree from P₀.property).mul
      ((isHomogeneous_X K (Sum.inl 0 : ProjectiveVars)).pow (b - p.natDegree))
    rwa [one_mul, Nat.add_sub_of_le fits] at homogeneous⟩
  have P_ne : P.val ≠ 0 := mul_ne_zero P₀_ne (pow_ne_zero _ (MvPolynomial.X_ne_zero _))
  have same_read : projectiveRead P.val = projectiveRead P₀.val := by
    change projectiveRead (P₀.val * MvPolynomial.X (Sum.inl 0) ^ (b - p.natDegree)) = _
    simp only [map_mul, map_pow, projectiveRead_homogenizer, one_pow, mul_one]
  have read_ne : projectiveRead P.val ≠ 0 := by
    rw [same_read]
    by_cases constant : p.natDegree = 0
    · exact read_ne_at_zero_degree P₀ constant P₀_ne
    · intro zero
      rw [zero, Polynomial.natDegree_zero, eq_comm] at degree
      exact constant degree
  let guard := prior * p.leadingCoeff * (projectiveRead P.val).leadingCoeff
  have guard_ne : guard ≠ 0 :=
    mul_ne_zero (mul_ne_zero prior_ne (Polynomial.leadingCoeff_ne_zero.mpr p_ne))
      (Polynomial.leadingCoeff_ne_zero.mpr read_ne)
  refine ⟨P, guard, P_ne, guard_ne, fun x hx => ?_⟩
  have nonzero : MvPolynomial.eval x prior * MvPolynomial.eval x p.leadingCoeff *
      MvPolynomial.eval x (projectiveRead P.val).leadingCoeff ≠ 0 := by
    simpa only [guard, map_mul] using hx
  have priorOpen := left_ne_zero_of_mul (left_ne_zero_of_mul nonzero)
  have equationOpen := right_ne_zero_of_mul (left_ne_zero_of_mul nonzero)
  refine ⟨priorOpen, equationOpen, fun U hU => graph_restriction_proportional P p x U hU ?_
    equationOpen (right_ne_zero_of_mul nonzero)⟩
  simpa only [same_read] using cross

section Dichotomy

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- With the actual polynomial coordinates selected by the binary kernel,
the all-fixed branch supplies P in the original annihilator. The degree
is the full homogeneous binary degree, even at infinity. -/
theorem fixed_of_selected_equation [Infinite K] (top : H Vars K d →ₗ[K] K) (s b : ℕ)
    (e : Basis ι K (AlgebraOf top)) (family : ι → MvPolynomial Chart K)
    (prior opened : ChartCoeffs K) (opened_ne : opened ≠ 0) (within : b ≤ d - s)
    (R : Exponent (Fin 2) b → ChartCoeffs K)
    (selected : ∀ x : Chart → K, MvPolynomial.eval x opened ≠ 0 →
      MvPolynomial.eval x prior ≠ 0 ∧ equationAt b R x ≠ 0 ∧
        K ∙ equationAt b R x = idealDegree (apolarIdeal (chartBinaryFamily top s e family x)) b)
    (uGrade : ∀ x : Chart → K, MvPolynomial.eval x prior ≠ 0 → evaluatedVector e family x ∈ grade top s)
    (cuts : ∀ x : Chart → K, MvPolynomial.eval x prior ≠ 0 →
      ∀ j, evaluatedVector e family x * chartForms top (annihilatorForm x j) = 0)
    (nonDominant : ∀ i : ↥(factorSupport (monicFraction (selectedPolynomial R))),
      ¬ Function.Injective (((value i.val).comp toChart).comp (rename pointIndex))) :
    ∃ (P : H Vars K b) (smaller : ChartCoeffs K), P.val ≠ 0 ∧ smaller ≠ 0 ∧
      P.val ∈ spanAnnihilator top (selectedSpan top e family prior) ∧
      ∀ x : Chart → K, MvPolynomial.eval x smaller ≠ 0 →
        MvPolynomial.eval x prior ≠ 0 ∧
          ∃ a : K, a ≠ 0 ∧ restrictDegree x b P = a • equationAt b R x := by
  have somePoint : ∃ x : Chart → K, MvPolynomial.eval x opened ≠ 0 := by
    by_contra! none
    exact opened_ne (zero_of_vanish_on_principal_open opened 1 one_ne_zero (fun x _ => none x))
  obtain ⟨x, hx⟩ := somePoint
  have p_ne := selectedPolynomial_ne R x (selected x hx).2.1
  obtain ⟨P, smaller, PN, SN, compare⟩ := exists_padded_fixed_chart p_ne (selectedPolynomial_degree_le R)
    opened opened_ne nonDominant
  have actual (x : Chart → K) (hx : MvPolynomial.eval x smaller ≠ 0) :
      MvPolynomial.eval x prior ≠ 0 ∧ MvPolynomial.eval x opened ≠ 0 ∧
        ∃ a : K, a ≠ 0 ∧ restrictDegree x b P = a • equationAt b R x := by
    have old := (compare x hx).1
    exact ⟨(selected x old).1, old, (compare x hx).2.2 _ (selectedPolynomial_specialize R x).symm⟩
  have binaryOn (x : Chart → K) (hx : MvPolynomial.eval x smaller ≠ 0) :
      (restrictDegree x b P).val ∈ apolarIdeal (binaryInverseForm top s (evaluatedVector e family x)) := by
    obtain ⟨_, old, a, _, equal⟩ := actual x hx
    have mem : equationAt b R x ∈ idealDegree (apolarIdeal (chartBinaryFamily top s e family x)) b := by
      rw [← (selected x old).2.2]
      exact Submodule.mem_span_singleton_self _
    rw [equal]
    change a • (equationAt b R x).val ∈ apolarIdeal (chartBinaryFamily top s e family x)
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    exact (apolarIdeal _).mul_mem_left _ mem
  exact ⟨P, smaller, PN, SN, spanAnnihilator_of_open_restrictions (s := s) top e family prior smaller
    SN within P (fun x hx => uGrade x (actual x hx).1)
    (fun x hx => cuts x (actual x hx).1) binaryOn,
    fun x hx => ⟨(actual x hx).1, (actual x hx).2.2⟩⟩

/-- Monic normalization does not change the exact factor labels used by
the dominant-root open theorem on the original numerator. -/
theorem factorSupport_monicFraction_eq {p : (ChartCoeffs K)[X]} (p_ne : p ≠ 0) :
    factorSupport (monicFraction p) = factorSupport (toFraction p) := by
  ext g
  have fraction_ne : toFraction p ≠ 0 := by
    simpa only [toFraction, Polynomial.map_zero] using toFraction_injective.ne p_ne
  have unit : IsUnit (Polynomial.C (toFraction p).leadingCoeff⁻¹) :=
    Polynomial.isUnit_C.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr fraction_ne)).isUnit
  rw [factor_membership (monicFraction p) (monicFraction_monic p_ne).ne_zero g,
    factor_membership (toFraction p) fraction_ne g, monicFraction, unit.dvd_mul_left]

set_option maxHeartbeats 600000 in
/-- The actual kernel-selected chart form has either a real dominant
generic factor of its original numerator, or a real homogeneous
equation of exactly b in the original J. No extra polynomial model for
the selected binary line is assumed, and factors at infinity are retained. -/
theorem select_actual_fixed_or_dominant [Infinite K] (top : H Vars K d →ₗ[K] K) (s b : ℕ)
    (e : Basis ι K (AlgebraOf top)) (family : ι → MvPolynomial Chart K)
    (prior : ChartCoeffs K) (prior_ne : prior ≠ 0) (within : b ≤ d - s)
    (relations : ∀ x : Chart → K, MvPolynomial.eval x prior ≠ 0 →
      Module.finrank K (idealDegree (apolarIdeal (chartBinaryFamily top s e family x)) b) = 1)
    (uGrade : ∀ x : Chart → K, MvPolynomial.eval x prior ≠ 0 → evaluatedVector e family x ∈ grade top s)
    (cuts : ∀ x : Chart → K, MvPolynomial.eval x prior ≠ 0 →
      ∀ j, evaluatedVector e family x * chartForms top (annihilatorForm x j) = 0) :
    ∃ (R : Exponent (Fin 2) b → ChartCoeffs K) (opened : ChartCoeffs K),
      opened ≠ 0 ∧ selectedPolynomial R ≠ 0 ∧
      (∀ x : Chart → K, MvPolynomial.eval x opened ≠ 0 →
        MvPolynomial.eval x prior ≠ 0 ∧ equationAt b R x ≠ 0 ∧
          K ∙ equationAt b R x = idealDegree (apolarIdeal (chartBinaryFamily top s e family x)) b) ∧
      ((∃ i : ↥(factorSupport (toFraction (selectedPolynomial R))),
          Function.Injective (((value i.val).comp toChart).comp (rename pointIndex))) ∨
        ∃ (P : H Vars K b) (smaller : ChartCoeffs K), P.val ≠ 0 ∧ smaller ≠ 0 ∧
          P.val ∈ spanAnnihilator top (selectedSpan top e family prior) ∧
          ∀ x : Chart → K, MvPolynomial.eval x smaller ≠ 0 →
            MvPolynomial.eval x prior ≠ 0 ∧
            ∃ a : K, a ≠ 0 ∧ restrictDegree x b P = a • equationAt b R x) := by
  classical
  obtain ⟨R, opened, opened_ne, _, selection⟩ :=
    select_binary_equation_of_line top s e family within prior prior_ne relations
  have somePoint : ∃ x : Chart → K, MvPolynomial.eval x opened ≠ 0 := by
    by_contra! none
    exact opened_ne (zero_of_vanish_on_principal_open opened 1 one_ne_zero (fun x _ => none x))
  obtain ⟨x, hx⟩ := somePoint
  have p_ne := selectedPolynomial_ne R x (selection x hx).2.1
  refine ⟨R, opened, opened_ne, p_ne, selection, ?_⟩
  by_cases leading : ∃ i : ↥(factorSupport (toFraction (selectedPolynomial R))),
      Function.Injective (((value i.val).comp toChart).comp (rename pointIndex))
  · exact Or.inl leading
  · apply Or.inr
    apply fixed_of_selected_equation top s b e family prior opened opened_ne within R selection uGrade cuts
    intro i h
    have belongs : i.val ∈ factorSupport (toFraction (selectedPolynomial R)) :=
      factorSupport_monicFraction_eq p_ne ▸ i.property
    exact leading ⟨⟨i.val, belongs⟩, h⟩

end Dichotomy

end

end KiwiLean.R402.SelectedFixedOrDominant
