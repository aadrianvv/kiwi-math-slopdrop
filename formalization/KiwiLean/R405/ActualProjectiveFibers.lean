import KiwiLean.R405.RationalSphereCharts
import KiwiLean.R405.ProjectiveRootTotal
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace KiwiLean.R405
open Set Polynomial
open scoped OnePoint Polynomial
noncomputable section

def fiberPolynomial (P Q : ℂ[X]) (y : OnePoint ℂ) : ℂ[X] :=
  y.elim Q (fun c => P-C c*Q)

def projectiveEquation (y : OnePoint ℂ) (a b : ℂ) : ℂ :=
  y.elim b (fun c => a-c*b)

theorem projective_pair_equation (a b : ℂ) (h : a≠0 ∨ b≠0) (y : OnePoint ℂ) :
    projectiveValue a b = y ↔ projectiveEquation y a b = 0 := by
  cases y using OnePoint.rec with
  | infty =>
    by_cases H : b=0 <;> simp [projectiveValue,projectiveEquation,H]
  | coe c =>
    by_cases H : b=0
    · have ha := h.resolve_right (not_not.mpr H)
      simp [projectiveValue,projectiveEquation,H,ha]
    · simp [projectiveValue,projectiveEquation,H,sub_eq_zero,div_eq_iff H]

theorem fiberPolynomial_eval (P Q : ℂ[X]) (y : OnePoint ℂ) (z : ℂ) :
    (fiberPolynomial P Q y).eval z = projectiveEquation y (P.eval z) (Q.eval z) := by
  cases y using OnePoint.rec <;> simp [fiberPolynomial,projectiveEquation,eval_sub,eval_mul]

theorem fiberPolynomial_coeff (P Q : ℂ[X]) (y : OnePoint ℂ) (n : ℕ) :
    (fiberPolynomial P Q y).coeff n = projectiveEquation y (P.coeff n) (Q.coeff n) := by
  cases y using OnePoint.rec <;> simp [fiberPolynomial,projectiveEquation,coeff_sub,coeff_C_mul]

theorem fiberPolynomial_nonzero (P Q : ℂ[X]) (y : OnePoint ℂ)
    (hQ : Q≠0) (hP : ∀ c : ℂ, P≠C c*Q) : fiberPolynomial P Q y ≠ 0 := by
  cases y using OnePoint.rec with
  | infty => exact hQ
  | coe c => exact sub_ne_zero.mpr (hP c)

theorem fiberPolynomial_degree (P Q : ℂ[X]) (y : OnePoint ℂ) (n : ℕ)
    (pn : P.natDegree≤n) (qn : Q.natDegree≤n) : (fiberPolynomial P Q y).natDegree≤n := by
  cases y using OnePoint.rec with
  | infty => exact qn
  | coe c =>
    exact (natDegree_sub_le ..).trans (max_le pn ((natDegree_C_mul_le _ _).trans qn))

theorem affine_fiber_iff (n : ℕ) (P Q : ℂ[X]) (y : OnePoint ℂ) (z : ℂ)
    (hno : ∀ z, P.eval z≠0 ∨ Q.eval z≠0) :
    sphereRational n P Q (z:OnePoint ℂ) = y ↔ (fiberPolynomial P Q y).IsRoot z := by
  change projectiveValue (P.eval z) (Q.eval z) = y ↔ (fiberPolynomial P Q y).eval z=0
  rw [fiberPolynomial_eval]
  exact projective_pair_equation _ _ (hno z) y

theorem infinity_fiber_iff (n : ℕ) (P Q : ℂ[X]) (y : OnePoint ℂ)
    (htop : P.coeff n≠0 ∨ Q.coeff n≠0) :
    sphereRational n P Q ∞ = y ↔ (reflect n (fiberPolynomial P Q y)).IsRoot 0 := by
  change projectiveValue (P.coeff n) (Q.coeff n) = y ↔ (reflect n (fiberPolynomial P Q y)).eval 0=0
  rw [reflected_eval_zero,fiberPolynomial_coeff]
  exact projective_pair_equation _ _ htop y

def sphereLocalOrder (n : ℕ) (P Q : ℂ[X]) (x : OnePoint ℂ) : ℕ :=
  x.elim ((reflect n (fiberPolynomial P Q (sphereRational n P Q ∞))).rootMultiplicity 0)
    (fun z => (fiberPolynomial P Q (sphereRational n P Q (z:OnePoint ℂ))).rootMultiplicity z)

theorem sphereLocalOrder_pos (n : ℕ) (P Q : ℂ[X])
    (hQ : Q≠0) (hP : ∀ c : ℂ, P≠C c*Q)
    (_pn : P.natDegree≤n) (_qn : Q.natDegree≤n)
    (hno : ∀ z, P.eval z≠0 ∨ Q.eval z≠0) (htop : P.coeff n≠0 ∨ Q.coeff n≠0)
    (x : OnePoint ℂ) : 0 < sphereLocalOrder n P Q x := by
  cases x using OnePoint.rec with
  | infty =>
    change 0 < (reflect n (fiberPolynomial P Q (sphereRational n P Q ∞))).rootMultiplicity 0
    have H := fiberPolynomial_nonzero P Q (sphereRational n P Q ∞) hQ hP
    have hr : reflect n (fiberPolynomial P Q (sphereRational n P Q ∞)) ≠ 0 := by
      intro h; apply H
      have E := congrArg (reflect n) h
      simpa only [reflect_reflect,reflect_zero] using E
    exact (rootMultiplicity_pos hr).2 ((infinity_fiber_iff n P Q _ htop).1 rfl)
  | coe z =>
    change 0 < (fiberPolynomial P Q (sphereRational n P Q (z:OnePoint ℂ))).rootMultiplicity z
    exact (rootMultiplicity_pos (fiberPolynomial_nonzero P Q _ hQ hP)).2
      ((affine_fiber_iff n P Q _ z hno).1 rfl)

def finiteAffineFiber (P Q : ℂ[X]) (y : OnePoint ℂ) : Finset (OnePoint ℂ) :=
  (fiberPolynomial P Q y).roots.toFinset.map ⟨(↑),OnePoint.coe_injective⟩

def exactSphereFiber (n : ℕ) (P Q : ℂ[X]) (y : OnePoint ℂ) : Finset (OnePoint ℂ) := by
  classical
  exact if sphereRational n P Q ∞ = y then insert ∞ (finiteAffineFiber P Q y)
  else finiteAffineFiber P Q y

theorem infinity_not_mem_affine (P Q : ℂ[X]) (y : OnePoint ℂ) :
    ∞ ∉ finiteAffineFiber P Q y := by
  simp [finiteAffineFiber]

theorem mem_exactSphereFiber (n : ℕ) (P Q : ℂ[X]) (y x : OnePoint ℂ)
    (hQ : Q≠0) (hP : ∀ c : ℂ, P≠C c*Q) (hno : ∀ z, P.eval z≠0 ∨ Q.eval z≠0) :
    x ∈ exactSphereFiber n P Q y ↔ sphereRational n P Q x=y := by
  classical
  cases x using OnePoint.rec with
  | infty =>
    by_cases H : sphereRational n P Q ∞=y <;> simp [exactSphereFiber,H,infinity_not_mem_affine]
  | coe z =>
    have H : (z:OnePoint ℂ) ∈ finiteAffineFiber P Q y ↔ sphereRational n P Q (z:OnePoint ℂ)=y := by
      rw [affine_fiber_iff n P Q y z hno]
      simp [finiteAffineFiber,Polynomial.mem_roots (fiberPolynomial_nonzero P Q y hQ hP)]
    by_cases h : sphereRational n P Q ∞=y <;> simp [exactSphereFiber,h,H]

theorem exactSphereFiber_degree (n : ℕ) (P Q : ℂ[X]) (y : OnePoint ℂ)
    (hQ : Q≠0) (hP : ∀ c : ℂ,P≠C c*Q) (pn : P.natDegree≤n) (qn : Q.natDegree≤n)
    (hno : ∀ z, P.eval z≠0 ∨ Q.eval z≠0) (htop : P.coeff n≠0 ∨ Q.coeff n≠0) :
    (∑ x ∈ exactSphereFiber n P Q y, sphereLocalOrder n P Q x) = n := by
  classical
  let R := fiberPolynomial P Q y
  have H := projective_root_total n R (fiberPolynomial_nonzero P Q y hQ hP)
    (fiberPolynomial_degree P Q y n pn qn) (IsAlgClosed.splits R)
  have Haff : (∑ x ∈ finiteAffineFiber P Q y, sphereLocalOrder n P Q x) =
      ∑ z ∈ R.roots.toFinset,R.rootMultiplicity z := by
    rw [finiteAffineFiber,Finset.sum_map]
    apply Finset.sum_congr rfl
    intro z hz
    have he := (affine_fiber_iff n P Q y z hno).2
      ((Polynomial.mem_roots (fiberPolynomial_nonzero P Q y hQ hP)).1 (Multiset.mem_toFinset.mp hz))
    change (fiberPolynomial P Q (sphereRational n P Q (z:OnePoint ℂ))).rootMultiplicity z = R.rootMultiplicity z
    rw [he]
  by_cases hy : sphereRational n P Q ∞=y
  · rw [exactSphereFiber,ite_eq_left hy,Finset.sum_insert (infinity_not_mem_affine P Q y),Haff]
    change (reflect n (fiberPolynomial P Q (sphereRational n P Q ∞))).rootMultiplicity 0 + _ = n
    rw [hy,add_comm]
    exact H
  · rw [exactSphereFiber,ite_eq_right hy,Haff]
    have hnroot : ¬ (reflect n R).IsRoot 0 := fun h => hy ((infinity_fiber_iff n P Q y htop).2 h)
    rw [rootMultiplicity_eq_zero hnroot,add_zero] at H
    exact H

#print axioms sphereLocalOrder_pos
#print axioms mem_exactSphereFiber
#print axioms exactSphereFiber_degree
end
end KiwiLean.R405
