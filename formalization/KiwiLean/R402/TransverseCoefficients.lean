module

public import KiwiLean.R402.TransverseSubstitution
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-!
# Actual leading coefficients of the pure transverse tests

Work through every affine line A₀+tA in the graph chart. The selected
family is polynomial, so its trace on a fixed test is a polynomial in t.
On the inherited principal open the trace factors through graph
restriction. Its polynomial identity then extends to the entire line;
the open is nonempty because A₀ is on it. This proves the vanishing
below order n and identifies the n-th coefficient with the selected
binary inverse form at A₀ applied to H(U)Q(AU), exactly R402 (4).
-/

namespace KiwiLean.R402.TransverseCoefficients

open scoped BigOperators
open MvPolynomial Module
open R401.ApolarTrace R401.ApolarAlgebra
open R402.ApolarChartFamily R402.GrassmannianSquareZero R402.PolynomialOpenSpan
open R402.GraphBinaryRestriction R402.TransverseSubstitution

noncomputable section

variable {K : Type*} [Field K]

/-- An affine line in the chart, now evaluated with a polynomial indeterminate. -/
def linePolynomial (A₀ A : Chart → K) : MvPolynomial Chart K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval (fun a => Polynomial.C (A₀ a) + Polynomial.C (A a) * Polynomial.X)

theorem eval_linePolynomial (A₀ A : Chart → K) (t : K) (p : MvPolynomial Chart K) :
    (linePolynomial A₀ A p).eval t = MvPolynomial.eval (lineChart A₀ A t) p := by
  have equal : (Polynomial.aeval t).comp (linePolynomial A₀ A) =
      MvPolynomial.aeval (lineChart A₀ A t) := by
    apply MvPolynomial.algHom_ext
    intro a
    simp only [AlgHom.comp_apply,linePolynomial,MvPolynomial.aeval_X,map_add,map_mul,
      Polynomial.aeval_C,Polynomial.aeval_X,Algebra.algebraMap_self,RingHom.id_apply,lineChart,mul_comm]
  exact DFunLike.congr_fun equal p

/-- Literal homogeneous ambient test H(U)Q(W−A₀U). -/
def ambientTest {k n : ℕ} (within : n ≤ k) (A₀ : Chart → K)
    (h : H (Fin 2) K (k-n)) (q : H (Fin 2) K n) : H Vars K k :=
  ⟨includeBinary h * centeredRight A₀ q, by
    have left : (includeBinary h.val).IsHomogeneous (k-n) :=
      (includeDegree (k-n) h).property
    have right : (centeredRight A₀ q).IsHomogeneous n := by
      simpa only [centeredRight,one_mul] using
        (MvPolynomial.IsHomogeneous.aeval q.property (fun j => (chartCutForm A₀ j : MvPolynomial Vars K))
          (fun j => (chartCutForm A₀ j).property))
    have product := left.mul right
    rwa [Nat.sub_add_cancel within] at product⟩

/-- Literal homogeneous binary test H(U)Q(AU). -/
def binaryTest {k n : ℕ} (within : n ≤ k) (A : Chart → K)
    (h : H (Fin 2) K (k-n)) (q : H (Fin 2) K n) : H (Fin 2) K k :=
  ⟨h.val * rightSubstitute A q, by
    have right : (rightSubstitute A q).IsHomogeneous n := by
      simpa only [rightSubstitute,one_mul] using
        (MvPolynomial.IsHomogeneous.aeval q.property (fun j => graphVariable A (Sum.inr j))
          (fun j => graphVariable_linear A (Sum.inr j)))
    have product := h.property.mul right
    rwa [Nat.sub_add_cancel within] at product⟩

theorem restrict_ambientTest {k n : ℕ} (within : n ≤ k) (A₀ A : Chart → K) (t : K)
    (h : H (Fin 2) K (k-n)) (q : H (Fin 2) K n) :
    restrictDegree (lineChart A₀ A t) k (ambientTest within A₀ h q) =
      t^n • binaryTest within A h q := by
  apply Subtype.ext
  change restrictToGraph (lineChart A₀ A t) (includeBinary h * centeredRight A₀ q) =
    (t^n) • (h.val * rightSubstitute A q)
  rw [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_pow]
  exact centered_test_restrict A₀ A t h q.property

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- Apply a fixed ambient linear functional to the coefficient family
on the affine line. -/
def familyOnLine (A₀ A : Chart → K) (P : ι → MvPolynomial Chart K) (v : ι → K) : Polynomial K :=
  ∑ j, linePolynomial A₀ A (P j) * Polynomial.C (v j)

theorem eval_familyOnLine (A₀ A : Chart → K) (P : ι → MvPolynomial Chart K) (t : K) (v : ι → K) :
    (familyOnLine A₀ A P v).eval t = ∑ j, MvPolynomial.eval (lineChart A₀ A t) (P j) * v j := by
  simp only [familyOnLine,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,eval_linePolynomial]

def ambientTraceLine (top : H Vars K d →ₗ[K] K) (s : ℕ) (e : Basis ι K (AlgebraOf top))
    (P : ι → MvPolynomial Chart K) (A₀ A : Chart → K) (f : H Vars K (d-s)) : Polynomial K :=
  familyOnLine A₀ A P (fun j => ambientInverseForm top s (e j) f)

def binaryTraceLine (top : H Vars K d →ₗ[K] K) (s : ℕ) (e : Basis ι K (AlgebraOf top))
    (P : ι → MvPolynomial Chart K) (A₀ A : Chart → K) (f : H (Fin 2) K (d-s)) : Polynomial K :=
  familyOnLine A₀ A P (fun j => binaryInverseForm top s (e j) f)

theorem eval_ambientTraceLine (top : H Vars K d →ₗ[K] K) (s : ℕ) (e : Basis ι K (AlgebraOf top))
    (P : ι → MvPolynomial Chart K) (A₀ A : Chart → K) (f : H Vars K (d-s)) (t : K) :
    (ambientTraceLine top s e P A₀ A f).eval t =
      ambientInverseForm top s (evaluatedVector e P (lineChart A₀ A t)) f := by
  rw [ambientTraceLine,eval_familyOnLine]
  change (∑ j, MvPolynomial.eval (lineChart A₀ A t) (P j) * ambientInverseForm top s (e j) f) =
    trace top (evaluatedVector e P (lineChart A₀ A t) * quotientMap top f)
  rw [evaluatedVector,Finset.sum_mul]
  simp_rw [smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
  rfl

theorem eval_binaryTraceLine (top : H Vars K d →ₗ[K] K) (s : ℕ) (e : Basis ι K (AlgebraOf top))
    (P : ι → MvPolynomial Chart K) (A₀ A : Chart → K) (f : H (Fin 2) K (d-s)) (t : K) :
    (binaryTraceLine top s e P A₀ A f).eval t =
      binaryInverseForm top s (evaluatedVector e P (lineChart A₀ A t)) f :=
  eval_ambientTraceLine top s e P A₀ A (includeDegree (d-s) f) t

/-- Vanishing on a principal open of a line determines its polynomial
when the line is not contained in the excluded hypersurface. -/
private theorem polynomial_eq_of_agree_on_open [Infinite K] (p r q : Polynomial K) (qNe : q ≠ 0)
    (agrees : ∀ x, q.eval x ≠ 0 → p.eval x = r.eval x) : p = r := by
  have productZero : (p-r)*q = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_univ.mono
    intro t _
    change ((p-r)*q).eval t = (0 : Polynomial K).eval t
    rw [Polynomial.eval_zero,Polynomial.eval_mul,Polynomial.eval_sub]
    by_cases killed : q.eval t = 0
    · rw [killed,mul_zero]
    · rw [agrees t killed,sub_self,zero_mul]
  exact sub_eq_zero.mp ((mul_eq_zero.mp productZero).resolve_right qNe)

/-- The entire polynomial identity on each line, before taking jets. -/
theorem transverse_line_trace [Infinite K] (top : H Vars K d →ₗ[K] K) (s : ℕ)
    (e : Basis ι K (AlgebraOf top)) (P : ι → MvPolynomial Chart K)
    (openPoly : MvPolynomial Chart K) (A₀ A : Chart → K)
    (baseOnOpen : MvPolynomial.eval A₀ openPoly ≠ 0)
    (kills : ∀ x : Chart → K, MvPolynomial.eval x openPoly ≠ 0 →
      ∀ j, evaluatedVector e P x * chartForms top (annihilatorForm x j) = 0)
    {n : ℕ} (within : n ≤ d-s) (h : H (Fin 2) K (d-s-n)) (q : H (Fin 2) K n) :
    ambientTraceLine top s e P A₀ A (ambientTest within A₀ h q) =
      Polynomial.X^n * binaryTraceLine top s e P A₀ A (binaryTest within A h q) := by
  let qLine := linePolynomial A₀ A openPoly
  have origin (a : Chart) : lineChart A₀ A (0 : K) a = A₀ a := by simp [lineChart]
  have baseEq : lineChart A₀ A (0 : K) = A₀ := funext origin
  have lineNe : qLine ≠ 0 := by
    intro vanish
    have equ := eval_linePolynomial A₀ A 0 openPoly
    change qLine.eval 0 = _ at equ
    rw [vanish,Polynomial.eval_zero,baseEq] at equ
    exact baseOnOpen equ.symm
  apply polynomial_eq_of_agree_on_open _ _ qLine lineNe
  intro t ht
  change (linePolynomial A₀ A openPoly).eval t ≠ 0 at ht
  rw [eval_linePolynomial] at ht
  rw [eval_ambientTraceLine,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,eval_binaryTraceLine]
  let x := lineChart A₀ A t
  let u := evaluatedVector e P x
  have factors := DFunLike.congr_fun (inverse_form_factors top (s:=s) x u (kills x ht))
    (ambientTest within A₀ h q)
  change ambientInverseForm top s u (ambientTest within A₀ h q) =
    binaryInverseForm top s u (restrictDegree x (d-s) (ambientTest within A₀ h q)) at factors
  rw [restrict_ambientTest,map_smul,smul_eq_mul] at factors
  exact factors

/-- Exact equation (4) in directional coefficient form: all lower
coefficients are zero, and the degree-n coefficient is the test on
the base plane's actual binary inverse form. -/
theorem transverse_initial_coefficient [Infinite K] (top : H Vars K d →ₗ[K] K) (s : ℕ)
    (e : Basis ι K (AlgebraOf top)) (P : ι → MvPolynomial Chart K)
    (openPoly : MvPolynomial Chart K) (A₀ A : Chart → K)
    (baseOnOpen : MvPolynomial.eval A₀ openPoly ≠ 0)
    (kills : ∀ x : Chart → K, MvPolynomial.eval x openPoly ≠ 0 →
      ∀ j, evaluatedVector e P x * chartForms top (annihilatorForm x j) = 0)
    {n : ℕ} (within : n ≤ d-s) (h : H (Fin 2) K (d-s-n)) (q : H (Fin 2) K n) :
    let T := ambientTraceLine top s e P A₀ A (ambientTest within A₀ h q)
    (∀ r<n, T.coeff r = 0) ∧
      T.coeff n = binaryInverseForm top s (evaluatedVector e P A₀) (binaryTest within A h q) := by
  dsimp only
  rw [transverse_line_trace top s e P openPoly A₀ A baseOnOpen kills within h q]
  constructor
  · intro r hr
    rw [Polynomial.coeff_X_pow_mul',ite_eq_right (Nat.not_le_of_lt hr)]
  · rw [Polynomial.coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero,eval_binaryTraceLine]
    congr 4
    funext a
    simp [lineChart]

end

end KiwiLean.R402.TransverseCoefficients
