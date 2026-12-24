module

public import KiwiLean.R402.GraphBinaryRestriction

@[expose] public section

/-!
# The pure transverse test on a graph

In centered ambient coordinates the two transverse variables are exactly
W_j − A₀U_j. On the graph of A₀+tA they restrict to t(AU)_j.
Degree n in the transverse variables therefore gives a genuine
factor t^n. Restricting A to w⊗ξ gives the separated factor
Q(w) H(U) ξ(U)^n used in R402 §2, equation (4).
-/

namespace KiwiLean.R402.TransverseSubstitution

open scoped BigOperators
open MvPolynomial Module
open R401.ApolarTrace R402.ApolarChartFamily R402.GrassmannianSquareZero R402.GraphBinaryRestriction

noncomputable section

variable {K : Type*} [Field K]

/-- Scaling all arguments scales a homogeneous evaluation by c^n. -/
theorem aeval_scale_homogeneous {σ A : Type*} [CommRing A] [Algebra K A]
    {p : MvPolynomial σ K} {n : ℕ} (hp : p.IsHomogeneous n) (c : A) (f : σ → A) :
    MvPolynomial.aeval (fun i => c*f i) p = c^n * MvPolynomial.aeval f p := by
  classical
  rw [← MvPolynomial.mem_homogeneousSubmodule,homogeneousSubmodule_eq_finsupp_supported] at hp
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum,Finset.mul_sum,MvPolynomial.aeval_monomial,Finsupp.prod,
    mul_pow,Finset.prod_mul_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have degree : (∑ i ∈ m.support, m i) = n := hp hm
  rw [Finset.prod_pow_eq_pow_sum,degree]
  ac_rfl

/-- The two linear forms obtained by evaluating the transverse
variables at AU. -/
def rightSubstitute (A : Chart → K) : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  MvPolynomial.aeval (fun j => graphVariable A (Sum.inr j))

/-- Substitution in the right variables after centering at the given plane. -/
def centeredRight (A₀ : Chart → K) : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial Vars K :=
  MvPolynomial.aeval (fun j => (chartCutForm A₀ j : MvPolynomial Vars K))

def lineChart (A₀ A : Chart → K) (t : K) : Chart → K :=
  fun a => A₀ a + t*A a

theorem centered_form_restrict (A₀ A : Chart → K) (t : K) (j : Fin 2) :
    restrictToGraph (lineChart A₀ A t) (chartCutForm A₀ j) =
      C t * graphVariable A (Sum.inr j) := by
  rw [chartCutForm_relation,map_sub]
  have includes := DFunLike.congr_fun (restrict_include_eq_id (lineChart A₀ A t))
    (graphVariable A₀ (Sum.inr j))
  change restrictToGraph (lineChart A₀ A t) (includeBinary (graphVariable A₀ (Sum.inr j))) =
    graphVariable A₀ (Sum.inr j) at includes
  rw [includes]
  simp only [restrictToGraph,MvPolynomial.aeval_X,graphVariable,Sum.elim_inr,graphMatrix,lineChart,
    map_add,map_mul,add_mul,Finset.sum_add_distrib,add_sub_cancel_left,Finset.mul_sum,mul_assoc]

/-- Restricting a genuinely homogeneous transverse test to A₀+tA
extracts exactly the predicted power t^n. -/
theorem centered_test_restrict (A₀ A : Chart → K) (t : K)
    (H₀ : MvPolynomial (Fin 2) K) {Q : MvPolynomial (Fin 2) K} {n : ℕ}
    (degree : Q.IsHomogeneous n) :
    restrictToGraph (lineChart A₀ A t) (includeBinary H₀ * centeredRight A₀ Q) =
      (C t)^n * (H₀ * rightSubstitute A Q) := by
  rw [map_mul]
  have leftEq := DFunLike.congr_fun (restrict_include_eq_id (lineChart A₀ A t)) H₀
  change restrictToGraph (lineChart A₀ A t) (includeBinary H₀) = H₀ at leftEq
  rw [leftEq,centeredRight,MvPolynomial.comp_aeval_apply]
  simp_rw [centered_form_restrict]
  rw [aeval_scale_homogeneous degree]
  exact mul_left_comm _ _ _

/-- The actual polynomial linear form ξ(U). -/
def binaryLinear (ξ : Fin 2 → K) : MvPolynomial (Fin 2) K :=
  ∑ i, C (ξ i) * X i

def rankOneChart (w ξ : Fin 2 → K) : Chart → K :=
  fun a => w a.1 * ξ a.2

private theorem rankOne_right_variable (w ξ : Fin 2 → K) (j : Fin 2) :
    graphVariable (rankOneChart w ξ) (Sum.inr j) = C (w j)*binaryLinear ξ := by
  simp only [graphVariable,Sum.elim_inr,graphMatrix,rankOneChart,map_mul,binaryLinear,
    Finset.mul_sum,mul_assoc]

/-- On rank-one directions, a transverse test separates the w and ξ
variables by the exact formula used for the baseline rank count. -/
theorem rankOne_test_separates (w ξ : Fin 2 → K)
    (H₀ : MvPolynomial (Fin 2) K) {Q : MvPolynomial (Fin 2) K} {n : ℕ}
    (degree : Q.IsHomogeneous n) :
    H₀ * rightSubstitute (rankOneChart w ξ) Q =
      C (MvPolynomial.eval w Q) * (H₀ * (binaryLinear ξ)^n) := by
  rw [rightSubstitute]
  simp_rw [rankOne_right_variable,mul_comm (C (w _))]
  rw [aeval_scale_homogeneous degree]
  have constants : MvPolynomial.aeval (fun j => C (w j) : Fin 2 → MvPolynomial (Fin 2) K) Q =
      C (MvPolynomial.eval w Q) := by
    have equality := (MvPolynomial.comp_aeval_apply w
      (Algebra.ofId K (MvPolynomial (Fin 2) K)) Q)
    exact equality.symm
  rw [constants]
  ac_rfl

end

end KiwiLean.R402.TransverseSubstitution
