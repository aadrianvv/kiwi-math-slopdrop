import KiwiLean.R405.ActualProjectiveFibers
import KiwiLean.R405.ProjectiveBranchTotal
import KiwiLean.R405.BranchMultiplicity
import KiwiLean.R405.OrbifoldDefect

namespace KiwiLean.R405
open Set Polynomial
open scoped OnePoint Polynomial
noncomputable section

def branchPolynomial (P Q : ℂ[X]) : ℂ[X] := P.derivative*Q-P*Q.derivative

theorem finite_branch_debit (n : ℕ) (P Q : ℂ[X]) (z : ℂ)
    (hQ : Q≠0) (hP : ∀ c : ℂ, P≠C c*Q)
    (hno : ∀ z, P.eval z≠0 ∨ Q.eval z≠0) :
    sphereLocalOrder n P Q (z:OnePoint ℂ)-1 = (branchPolynomial P Q).rootMultiplicity z := by
  by_cases h : Q.eval z=0
  · have he : sphereRational n P Q (z:OnePoint ℂ) = ∞ := by simp [sphereRational,projectiveValue,h]
    change (fiberPolynomial P Q (sphereRational n P Q (z:OnePoint ℂ))).rootMultiplicity z-1 = _
    rw [he]
    change Q.rootMultiplicity z-1 = _
    exact (pole_wronskian_order P Q z hQ h ((hno z).resolve_right (not_not.mpr h))).symm
  · let c := P.eval z/Q.eval z
    have he : sphereRational n P Q (z:OnePoint ℂ) = (c:OnePoint ℂ) := by simp [sphereRational,projectiveValue,h,c]
    have hz : (P-C c*Q).IsRoot z := (affine_fiber_iff n P Q (c:OnePoint ℂ) z hno).1 he
    change (fiberPolynomial P Q (sphereRational n P Q (z:OnePoint ℂ))).rootMultiplicity z-1 = _
    rw [he]
    change (P-C c*Q).rootMultiplicity z-1 = _
    exact (finite_target_wronskian_order P Q z c (sub_ne_zero.mpr (hP c)) hz h).symm

theorem infinity_branch_debit (n : ℕ) (P Q : ℂ[X])
    (hQ : Q≠0) (hP : ∀ c : ℂ, P≠C c*Q)
    (htop : P.coeff n≠0 ∨ Q.coeff n≠0) :
    sphereLocalOrder n P Q ∞-1 = (branchPolynomial (reflect n P) (reflect n Q)).rootMultiplicity 0 := by
  let A := reflect n P
  let B := reflect n Q
  have Bne : B≠0 := by
    intro H
    apply hQ
    simpa only [B,reflect_reflect,reflect_zero] using congrArg (reflect n) H
  by_cases h : Q.coeff n=0
  · have he : sphereRational n P Q ∞ = ∞ := by simp [sphereRational,projectiveValue,h]
    change (reflect n (fiberPolynomial P Q (sphereRational n P Q ∞))).rootMultiplicity 0-1 = _
    rw [he]
    change B.rootMultiplicity 0-1 = _
    have hz : B.IsRoot 0 := by change B.eval 0=0; simp [B,reflected_eval_zero,h]
    have ha : A.eval 0≠0 := by simp [A,reflected_eval_zero,(htop.resolve_right (not_not.mpr h))]
    exact (pole_wronskian_order A B 0 Bne hz ha).symm
  · let c := P.coeff n/Q.coeff n
    have he : sphereRational n P Q ∞ = (c:OnePoint ℂ) := by simp [sphereRational,projectiveValue,h,c]
    have hz : (reflect n (fiberPolynomial P Q (c:OnePoint ℂ))).IsRoot 0 :=
      (infinity_fiber_iff n P Q _ htop).1 he
    have hh : reflect n (fiberPolynomial P Q (c:OnePoint ℂ)) = A-C c*B := by
      change reflect n (P-C c*Q) = A-C c*B
      rw [reflect_sub,reflect_C_mul]
    have Hne : A-C c*B≠0 := by
      rw [←hh]
      intro H
      exact (fiberPolynomial_nonzero P Q (c:OnePoint ℂ) hQ hP)
        (by simpa only [reflect_reflect,reflect_zero] using congrArg (reflect n) H)
    have hbe : B.eval 0≠0 := by simpa [B,reflected_eval_zero] using h
    change (reflect n (fiberPolynomial P Q (sphereRational n P Q ∞))).rootMultiplicity 0-1 = _
    rw [he,hh]
    exact (finite_target_wronskian_order A B 0 c Hne (hh ▸ hz) hbe).symm

def sphereCriticalSuperset (P Q : ℂ[X]) : Finset (OnePoint ℂ) := by
  classical
  exact insert ∞ ((branchPolynomial P Q).roots.toFinset.map ⟨(↑),OnePoint.coe_injective⟩)

theorem sphereCriticalSuperset_unramified (n : ℕ) (P Q : ℂ[X])
    (hQ : Q≠0) (hP : ∀ c : ℂ, P≠C c*Q) (pn : P.natDegree≤n) (qn : Q.natDegree≤n)
    (hno : ∀ z, P.eval z≠0 ∨ Q.eval z≠0) (htop : P.coeff n≠0 ∨ Q.coeff n≠0)
    (hW : branchPolynomial P Q ≠ 0) (x : OnePoint ℂ)
    (hx : x∉sphereCriticalSuperset P Q) : sphereLocalOrder n P Q x=1 := by
  classical
  cases x using OnePoint.rec with
  | infty => exact (hx (by simp [sphereCriticalSuperset])).elim
  | coe z =>
    have H : ¬ (branchPolynomial P Q).IsRoot z := by
      intro hz
      apply hx
      simp [sphereCriticalSuperset,Polynomial.mem_roots hW]
      exact hz
    have he := finite_branch_debit n P Q z hQ hP hno
    rw [rootMultiplicity_eq_zero H] at he
    have hp := sphereLocalOrder_pos n P Q hQ hP pn qn hno htop (z:OnePoint ℂ)
    omega

theorem exactSphereHurwitz (n : ℕ) (hn : 2≤n) (P Q : ℂ[X])
    (hQ : Q≠0) (hP : ∀ c : ℂ, P≠C c*Q) (pn : P.natDegree≤n) (qn : Q.natDegree≤n)
    (hno : ∀ z, P.eval z≠0 ∨ Q.eval z≠0) (htop : P.coeff n≠0 ∨ Q.coeff n≠0)
    (hW : branchPolynomial P Q ≠ 0) :
    (∑ x ∈ sphereCriticalSuperset P Q, ((sphereLocalOrder n P Q x:ℝ)-1)) = 2*n-2 := by
  classical
  have hcast (x : OnePoint ℂ) : ((sphereLocalOrder n P Q x:ℝ)-1) =
      ((sphereLocalOrder n P Q x-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (Nat.one_le_of_lt (sphereLocalOrder_pos n P Q hQ hP pn qn hno htop x)),Nat.cast_one]
  simp_rw [hcast]
  have H : (∑ x ∈ sphereCriticalSuperset P Q, (sphereLocalOrder n P Q x-1)) = 2*n-2 := by
    unfold sphereCriticalSuperset
    rw [Finset.sum_insert (by simp),Finset.sum_map,infinity_branch_debit n P Q hQ hP htop]
    simp only [Function.Embedding.coeFn_mk]
    simp_rw [finite_branch_debit n P Q _ hQ hP hno]
    rw [add_comm]
    exact projective_branch_total n (by omega) P Q pn qn hW (IsAlgClosed.splits _)
  rw [← Nat.cast_sum,H,Nat.cast_sub (show 2≤2*n by omega)]
  norm_num

/-- All data for the ordinary sphere Riemann–Hurwitz formula are now taken
from the actual rational map and the actual local root orders. -/
def actualSphereBranchData (n : ℕ) (hn : 2≤n) (P Q : ℂ[X])
    (hQ : Q≠0) (hP : ∀ c : ℂ, P≠C c*Q) (pn : P.natDegree≤n) (qn : Q.natDegree≤n)
    (hno : ∀ z, P.eval z≠0 ∨ Q.eval z≠0) (htop : P.coeff n≠0 ∨ Q.coeff n≠0)
    (hW : branchPolynomial P Q ≠ 0) : SphereBranchData (sphereRational n P Q) where
  degree := n
  degree_ge := hn
  e := sphereLocalOrder n P Q
  epos := sphereLocalOrder_pos n P Q hQ hP pn qn hno htop
  fiber := exactSphereFiber n P Q
  mem_fiber := fun x y => mem_exactSphereFiber n P Q y x hQ hP hno
  fiber_degree := fun y => exactSphereFiber_degree n P Q y hQ hP pn qn hno htop
  critical := sphereCriticalSuperset P Q
  unramified := sphereCriticalSuperset_unramified n P Q hQ hP pn qn hno htop hW
  hurwitz := exactSphereHurwitz n hn P Q hQ hP pn qn hno htop hW

/-- The nonzero Wronskian is automatic for a normalized nonconstant
projective pair. A root of whichever full-degree polynomial is chosen cannot
also be a root of the other polynomial. -/
theorem branchPolynomial_nonzero (n : ℕ) (hn : 1≤n) (P Q : ℂ[X])
    (htop : P.coeff n≠0 ∨ Q.coeff n≠0)
    (hno : ∀ z, P.eval z≠0 ∨ Q.eval z≠0) : branchPolynomial P Q ≠ 0 := by
  intro hW
  have E : P.derivative*Q=P*Q.derivative := sub_eq_zero.mp hW
  rcases htop with hp | hq
  · have hP : P≠0 := by rintro rfl; simp at hp
    have Hpos : 0<P.natDegree := lt_of_lt_of_le (by omega : 0<n) (le_natDegree_of_ne_zero hp)
    obtain ⟨z,hz⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.mp Hpos)
    have hz' := isRoot_of_isRoot_of_dvd_derivative_mul hP ⟨Q.derivative,E⟩ hz
    exact ((hno z).resolve_left (not_not.mpr hz)) hz'
  · have hQ : Q≠0 := by rintro rfl; simp at hq
    have Hpos : 0<Q.natDegree := lt_of_lt_of_le (by omega : 0<n) (le_natDegree_of_ne_zero hq)
    obtain ⟨z,hz⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.mp Hpos)
    have E' : Q.derivative*P=Q*P.derivative := by simpa [mul_comm] using E.symm
    have hz' := isRoot_of_isRoot_of_dvd_derivative_mul hQ ⟨P.derivative,E'⟩ hz
    exact ((hno z).resolve_right (not_not.mpr hz)) hz'

/-- Actual ordinary branch data with no extra nonzero-Wronskian premise. -/
def normalizedSphereBranchData (n : ℕ) (hn : 2≤n) (P Q : ℂ[X])
    (hQ : Q≠0) (hP : ∀ c : ℂ, P≠C c*Q) (pn : P.natDegree≤n) (qn : Q.natDegree≤n)
    (hno : ∀ z, P.eval z≠0 ∨ Q.eval z≠0) (htop : P.coeff n≠0 ∨ Q.coeff n≠0) :
    SphereBranchData (sphereRational n P Q) :=
  actualSphereBranchData n hn P Q hQ hP pn qn hno htop
    (branchPolynomial_nonzero n (by omega) P Q htop hno)

#print axioms finite_branch_debit
#print axioms infinity_branch_debit
#print axioms actualSphereBranchData
#print axioms normalizedSphereBranchData
end
end KiwiLean.R405
