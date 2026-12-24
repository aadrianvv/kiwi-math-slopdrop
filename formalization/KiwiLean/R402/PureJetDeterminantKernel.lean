module

public import KiwiLean.R402.MixedJetProjection
public import KiwiLean.R402.MultivariateChartJets
public import Mathlib.Algebra.CharZero.Infinite

@[expose] public section

/-!
# R402 §2: the pure transverse jets really lie in the determinant kernel

Represent the fixed binary functional on the degree-n forms by finitely
many point evaluations. At each supporting point the actual Eq.(4)
polynomial is Q(Au), annihilated by the determinant of partial derivatives.
The representation also links the real ambient trace jet to the same
polynomial, rather than using a separate directional substitute.
-/

set_option autoImplicit false

open MvPolynomial Finset Module
open scoped BigOperators

namespace KiwiLean.R402.PureJetDeterminantKernel

open R401.ApolarTrace R401.ApolarAlgebra
open GrassmannianSquareZero ApolarChartFamily GraphBinaryRestriction PolynomialOpenSpan
open TransverseSubstitution TransverseCoefficients ChartJetFiltration MultivariateChartJets
open MixedJetDifferential MixedJetProjection

noncomputable section

variable {K : Type*} [Field K]

/-- Evaluation at n+1 nodes of an explicitly binary form of homogeneous degree n. -/
def nodalEvaluation {n : ℕ} (t : Fin (n + 1) → K) :
    Grade K n →ₗ[K] (Fin (n + 1) → K) :=
  LinearMap.pi (fun i => (MvPolynomial.aeval (rootVector (t i))).toLinearMap.comp
    (Grade K n).subtype)

theorem nodalEvaluation_apply {n : ℕ} (t : Fin (n + 1) → K) (Q : Grade K n)
    (i : Fin (n + 1)) : nodalEvaluation t Q i = MvPolynomial.eval (rootVector (t i)) Q := by
  simp [nodalEvaluation, MvPolynomial.aeval_eq_eval]

/-- Lagrange surjectivity and the exact grade dimension give a basis of evaluations. -/
def nodalEvaluationEquiv {n : ℕ} (t : Fin (n + 1) → K) (distinct : Function.Injective t) :
    Grade K n ≃ₗ[K] (Fin (n + 1) → K) := by
  let _ : Module.Finite K (Grade K n) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin 2) K n)
  have onto : Function.Surjective (nodalEvaluation t) := by
    intro values
    obtain ⟨Q, hQ⟩ := exists_interpolating_form distinct le_rfl values
    exact ⟨Q, funext fun i => (nodalEvaluation_apply t Q i).trans (hQ i)⟩
  have sameSize : Module.finrank K (Grade K n) = Module.finrank K (Fin (n + 1) → K) := by
    rw [MixedJetProjection.grade_finrank, Module.finrank_fin_fun]
  exact LinearEquiv.ofBijective (nodalEvaluation t)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank sameSize).mpr onto, onto⟩

/-- Any degree-n linear functional is a linear combination of evaluations on the n+1 nodes. -/
theorem exists_nodal_weights {n : ℕ} (t : Fin (n + 1) → K) (distinct : Function.Injective t)
    (F : Grade K n →ₗ[K] K) :
    ∃ weights : Fin (n + 1) → K, ∀ Q : Grade K n,
      F Q = ∑ i, weights i * MvPolynomial.eval (rootVector (t i)) Q := by
  let e := nodalEvaluationEquiv t distinct
  let unit (i : Fin (n + 1)) : Fin (n + 1) → K := Pi.single i 1
  refine ⟨fun i => F (e.symm (unit i)), ?_⟩
  intro Q
  have decompose : (∑ i, (e Q i) • unit i) = e Q := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [unit]
    · intro i _ different
      simp [unit, Pi.single_eq_of_ne (Ne.symm different)]
    · simp
  calc
    _ = F (e.symm (e Q)) := (congrArg F (e.symm_apply_apply Q)).symm
    _ = F (e.symm (∑ i, (e Q i) • unit i)) := congrArg (fun x => F (e.symm x)) decompose.symm
    _ = _ := by
      simp only [map_sum, map_smul, smul_eq_mul]
      apply sum_congr rfl
      intro i _
      change nodalEvaluation t Q i * F (e.symm (unit i)) = _
      rw [nodalEvaluation_apply, mul_comm]

/-- For a fixed H, insert multiplication by H into the top binary functional. -/
def multiplyByPureTest {k n : ℕ} (within : n ≤ k) (H₀ : Grade K (k - n)) :
    Grade K n →ₗ[K] Grade K k where
  toFun Q := ⟨(H₀ : Binary K) * (Q : Binary K), by
    apply (mem_homogeneousSubmodule _ _).mpr
    simpa only [Nat.sub_add_cancel within] using
      (show (H₀ : Binary K).IsHomogeneous (k - n) from H₀.property).mul
        (show (Q : Binary K).IsHomogeneous n from Q.property)⟩
  map_add' Q Q' := Subtype.ext (mul_add _ _ _)
  map_smul' c Q := by
    apply Subtype.ext
    change (H₀ : Binary K) * (c • (Q : Binary K)) = c • ((H₀ : Binary K) * (Q : Binary K))
    exact mul_smul_comm _ _ _

private def rightOnGrade (A : Chart → K) (n : ℕ) (Q : Grade K n) : Grade K n :=
  ⟨rightSubstitute A Q, by
    apply (mem_homogeneousSubmodule _ _).mpr
    simpa only [rightSubstitute, one_mul] using
      (show (Q : Binary K).IsHomogeneous n from Q.property).aeval _
        (fun i => graphVariable_linear A (Sum.inr i))⟩

/-- Freezing the matrix and then the binary point is the same as freezing the
binary point and then the matrix. Both use the same row orientation (j,i). -/
theorem eval_rightSubstitute_eq_eval_pullback (A : Chart → K) (u : Fin 2 → K)
    (Q : Binary K) :
    MvPolynomial.eval u (rightSubstitute A Q) = MvPolynomial.eval A (pullback u Q) := by
  have same :
      (MvPolynomial.aeval u).comp (rightSubstitute A) =
        (MvPolynomial.aeval A).comp (pullback u) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [rightSubstitute, graphVariable, graphMatrix, pullback, rowLinear, Fin.sum_univ_two, mul_comm]
  simpa only [AlgHom.comp_apply, MvPolynomial.aeval_eq_eval] using DFunLike.congr_fun same Q

/-- If an actual multivariate polynomial reads as the pure Eq.(4) test at every
direction, then the determinant differential kills that polynomial. -/
theorem determinant_kills_pureTest [CharZero K] {k n : ℕ} (within : n ≤ k)
    (F : Grade K k →ₗ[K] K) (H₀ : Grade K (k - n)) (Q : Grade K n) (J : Parameters K)
    (reads : ∀ A : Chart → K, MvPolynomial.eval A J = F (binaryTest within A H₀ Q)) :
    determinantDifferential J = 0 := by
  let t : Fin (n + 1) → K := fun i => (i.val : K)
  have distinct : Function.Injective t := fun i j eq => Fin.ext (Nat.cast_injective eq)
  obtain ⟨weights, hWeights⟩ := exists_nodal_weights t distinct (F.comp (multiplyByPureTest within H₀))
  let rep : Parameters K := ∑ i, weights i • pullback (rootVector (t i)) (Q : Binary K)
  have j_eq : J = rep := by
    apply chartEvaluation_injective
    funext A
    change MvPolynomial.eval A J = MvPolynomial.eval A rep
    rw [reads A]
    change F ((multiplyByPureTest within H₀) (rightOnGrade A n Q)) = _
    rw [← LinearMap.comp_apply, hWeights]
    simp only [rep, rightOnGrade, map_sum, smul_eq_C_mul, map_mul, eval_C,
      eval_rightSubstitute_eq_eval_pullback]
  rw [j_eq]
  simp only [rep, map_sum, map_smul, determinant_pullback, smul_zero, sum_const_zero]

section Actual

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- Span of the actual polynomial jets supplied by the pure Eq.(4) ambient test. -/
def actualPureJetSpan (top : H Vars K d →ₗ[K] K) (s : ℕ) (e : Basis ι K (AlgebraOf top))
    (P : ι → MvPolynomial Chart K) (A₀ : Chart → K) {n : ℕ} (within : n ≤ d - s) :
    Submodule K (Parameters K) :=
  Submodule.span K { J | ∃ (H₀ : Grade K (d - s - n)) (Q : Grade K n),
    polynomialJet (ambientTracePolynomial top s e P) A₀ n (ambientTest within A₀ H₀ Q) = J }

/-- Form's actual homogeneous jet for the pure transverse ambient test is the exact
Eq.(4) polynomial, hence it is killed by D. -/
theorem determinant_kills_actualPureJet [CharZero K] (top : H Vars K d →ₗ[K] K) (s : ℕ)
    (e : Basis ι K (AlgebraOf top)) (P : ι → MvPolynomial Chart K)
    (openPoly : MvPolynomial Chart K) (A₀ : Chart → K)
    (baseOnOpen : MvPolynomial.eval A₀ openPoly ≠ 0)
    (kills : ∀ x : Chart → K, MvPolynomial.eval x openPoly ≠ 0 →
      ∀ j, evaluatedVector e P x * chartForms top (annihilatorForm x j) = 0)
    {n : ℕ} (within : n ≤ d - s) (H₀ : Grade K (d - s - n)) (Q : Grade K n) :
    determinantDifferential
      (polynomialJet (ambientTracePolynomial top s e P) A₀ n (ambientTest within A₀ H₀ Q)) = 0 := by
  apply determinant_kills_pureTest within (binaryInverseForm top s (evaluatedVector e P A₀)) H₀ Q
  intro A
  rw [eval_polynomialJet]
  change (linePolynomial A₀ A (ambientTracePolynomial top s e P (ambientTest within A₀ H₀ Q))).coeff n = _
  rw [line_ambientTracePolynomial]
  exact (transverse_initial_coefficient top s e P openPoly A₀ A baseOnOpen kills within H₀ Q).2

/-- The entire pure span is available in the actual n-th polynomial jet space. -/
theorem actualPureJetSpan_le_polynomialJetSpace [CharZero K]
    (top : H Vars K d →ₗ[K] K) (s : ℕ) (e : Basis ι K (AlgebraOf top))
    (P : ι → MvPolynomial Chart K) (openPoly : MvPolynomial Chart K) (A₀ : Chart → K)
    (baseOnOpen : MvPolynomial.eval A₀ openPoly ≠ 0)
    (kills : ∀ x : Chart → K, MvPolynomial.eval x openPoly ≠ 0 →
      ∀ j, evaluatedVector e P x * chartForms top (annihilatorForm x j) = 0)
    {n : ℕ} (within : n ≤ d - s) :
    actualPureJetSpan top s e P A₀ within ≤ polynomialJetSpace (ambientTracePolynomial top s e P) A₀ n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨H₀, Q, rfl⟩
  refine ⟨ambientTest within A₀ H₀ Q, ?_, rfl⟩
  apply (mem_lowerTests _ _).mpr
  intro r lower A
  rw [line_ambientTracePolynomial]
  exact (transverse_initial_coefficient top s e P openPoly A₀ A baseOnOpen kills within H₀ Q).1 r lower

/-- The actual pure Eq.(4) span lies in the kernel of every positive determinant power,
ready to combine with the later layers in Equation (10). -/
theorem actualPureJetSpan_le_ker_pow [CharZero K]
    (top : H Vars K d →ₗ[K] K) (s : ℕ) (e : Basis ι K (AlgebraOf top))
    (P : ι → MvPolynomial Chart K) (openPoly : MvPolynomial Chart K) (A₀ : Chart → K)
    (baseOnOpen : MvPolynomial.eval A₀ openPoly ≠ 0)
    (kills : ∀ x : Chart → K, MvPolynomial.eval x openPoly ≠ 0 →
      ∀ j, evaluatedVector e P x * chartForms top (annihilatorForm x j) = 0)
    {n : ℕ} (within : n ≤ d - s) {r : ℕ} (positive : 0 < r) :
    actualPureJetSpan top s e P A₀ within ≤ LinearMap.ker (determinantDifferential ^ r) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨H₀, Q, rfl⟩
  change (determinantDifferential ^ r)
    (polynomialJet (ambientTracePolynomial top s e P) A₀ n (ambientTest within A₀ H₀ Q)) = 0
  cases r with
  | zero => exact (Nat.lt_irrefl _ positive).elim
  | succ r =>
    rw [pow_succ, Module.End.mul_apply,
      determinant_kills_actualPureJet top s e P openPoly A₀ baseOnOpen kills within H₀ Q, map_zero]

theorem actualPureJetSpan_finite (top : H Vars K d →ₗ[K] K) (s : ℕ)
    (e : Basis ι K (AlgebraOf top)) (P : ι → MvPolynomial Chart K) (A₀ : Chart → K)
    {n : ℕ} (within : n ≤ d - s) :
    Module.Finite K (actualPureJetSpan top s e P A₀ within) := by
  have h : actualPureJetSpan top s e P A₀ within ≤ homogeneousSubmodule Chart K n := by
    apply Submodule.span_le.mpr
    rintro _ ⟨H₀, Q, rfl⟩
    exact homogeneousComponent_mem n
      (translateChart A₀ (ambientTracePolynomial top s e P (ambientTest within A₀ H₀ Q)))
  let _ : Module.Finite K (homogeneousSubmodule Chart K n) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg Chart K n)
  exact Module.Finite.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

end Actual

end

end KiwiLean.R402.PureJetDeterminantKernel
