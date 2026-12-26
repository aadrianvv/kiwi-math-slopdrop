import KiwiLean.R405.ActualProjectiveFibers
import KiwiLean.R405.AnalyticRootOrder

namespace KiwiLean.R405
open Polynomial
open scoped OnePoint Polynomial
noncomputable section

def sphericalBase (x : OnePoint ℂ) : ℂ := x.elim 0 id

def sphericalNumerator (n : ℕ) (P : ℂ[X]) (x : OnePoint ℂ) : ℂ[X] :=
  x.elim (reflect n P) (fun _ => P)

def centeredSphericalGerm (n : ℕ) (P Q : ℂ[X]) (x : OnePoint ℂ) : ℂ → ℂ :=
  let A := sphericalNumerator n P x
  let B := sphericalNumerator n Q x
  (sphereRational n P Q x).elim (fun t => B.eval t/A.eval t)
    (fun c t => A.eval t/B.eval t-c)

theorem centered_spherical_order (n : ℕ) (P Q : ℂ[X])
    (hQ : Q≠0) (hP : ∀ c : ℂ, P≠C c*Q)
    (hno : ∀ z, P.eval z≠0 ∨ Q.eval z≠0)
    (htop : P.coeff n≠0 ∨ Q.coeff n≠0)
    (x : OnePoint ℂ) :
    analyticOrderAt (centeredSphericalGerm n P Q x) (sphericalBase x) =
      (sphereLocalOrder n P Q x:ℕ∞) := by
  cases x using OnePoint.rec with
  | coe z =>
    by_cases h : Q.eval z=0
    · have he : sphereRational n P Q (z:OnePoint ℂ)=∞ := by simp [sphereRational,projectiveValue,h]
      unfold centeredSphericalGerm
      rw [he]
      change analyticOrderAt (fun t => Q.eval t/P.eval t) z =
        ((fiberPolynomial P Q (sphereRational n P Q (z:OnePoint ℂ))).rootMultiplicity z:ℕ∞)
      rw [he]
      change analyticOrderAt (fun t => Q.eval t/P.eval t) z = (Q.rootMultiplicity z:ℕ∞)
      exact analytic_ratio_root_order Q P z hQ ((hno z).resolve_right (not_not.mpr h))
    · let c := P.eval z/Q.eval z
      have he : sphereRational n P Q (z:OnePoint ℂ)=(c:OnePoint ℂ) := by simp [sphereRational,projectiveValue,h,c]
      unfold centeredSphericalGerm
      rw [he]
      change analyticOrderAt (fun t => P.eval t/Q.eval t-c) z =
        ((fiberPolynomial P Q (sphereRational n P Q (z:OnePoint ℂ))).rootMultiplicity z:ℕ∞)
      rw [he]
      change analyticOrderAt (fun t => P.eval t/Q.eval t-c) z = ((P-C c*Q).rootMultiplicity z:ℕ∞)
      exact analytic_finite_target_order P Q z c (sub_ne_zero.mpr (hP c)) h
  | infty =>
    let A := reflect n P
    let B := reflect n Q
    have Bne : B≠0 := by
      intro H; apply hQ
      simpa only [B,reflect_reflect,reflect_zero] using congrArg (reflect n) H
    by_cases h : Q.coeff n=0
    · have he : sphereRational n P Q ∞=∞ := by simp [sphereRational,projectiveValue,h]
      unfold centeredSphericalGerm
      rw [he]
      change analyticOrderAt (fun t => B.eval t/A.eval t) 0 =
        ((reflect n (fiberPolynomial P Q (sphereRational n P Q ∞))).rootMultiplicity 0:ℕ∞)
      rw [he]
      change analyticOrderAt (fun t => B.eval t/A.eval t) 0 = (B.rootMultiplicity 0:ℕ∞)
      have ha : A.eval 0≠0 := by simp [A,reflected_eval_zero,(htop.resolve_right (not_not.mpr h))]
      exact analytic_ratio_root_order B A 0 Bne ha
    · let c := P.coeff n/Q.coeff n
      have he : sphereRational n P Q ∞=(c:OnePoint ℂ) := by simp [sphereRational,projectiveValue,h,c]
      have hh : reflect n (fiberPolynomial P Q (c:OnePoint ℂ)) = A-C c*B := by
        change reflect n (P-C c*Q) = A-C c*B
        rw [reflect_sub,reflect_C_mul]
      have Hne : A-C c*B≠0 := by
        rw [←hh]
        intro H
        exact (fiberPolynomial_nonzero P Q (c:OnePoint ℂ) hQ hP)
          (by simpa only [reflect_reflect,reflect_zero] using congrArg (reflect n) H)
      have hbe : B.eval 0≠0 := by simpa [B,reflected_eval_zero] using h
      unfold centeredSphericalGerm
      rw [he]
      change analyticOrderAt (fun t => A.eval t/B.eval t-c) 0 =
        ((reflect n (fiberPolynomial P Q (sphereRational n P Q ∞))).rootMultiplicity 0:ℕ∞)
      rw [he,hh]
      exact analytic_finite_target_order A B 0 c Hne hbe

#print axioms centered_spherical_order
end
end KiwiLean.R405
