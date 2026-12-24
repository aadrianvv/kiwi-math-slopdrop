import FiniteStateIntegralEigenvalue
import Mathlib.Algebra.Polynomial.Expand

namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators Classical

/-- After removing the common multiplicity at a fixed root of unity,
the Mahler multiplier divided by the derivative contribution is integral. -/
theorem mahler_leading_eigenvalue {ι : Type*} [Finite ι] {β m : ℕ} (hβ : 0 < β)
    {ζ : ℂ} (hζ0 : ζ ≠ 0) (hζ : ζ^β = ζ) (hζint : IsIntegral ℤ ζ)
    (P T : ι → ℂ[X]) (K : ℂ[X])
    (δ : ι → Fin β → ι)
    (hfactor : ∀ i, P i = (Polynomial.X - Polynomial.C ζ)^m * T i)
    (hT : ∃ i, (T i).eval ζ ≠ 0)
    (hstep : ∀ i, P i * K = ∑ j : Fin β, Polynomial.X^j.val * Polynomial.expand ℂ β (P (δ i j))) :
    IsIntegral ℤ (K.eval ζ / (((β : ℂ) * ζ^(β-1))^m)) := by
  let L : ℂ[X] := Polynomial.X - Polynomial.C ζ
  have hL : L ≠ 0 := Polynomial.X_sub_C_ne_zero ζ
  have hdvd : L ∣ (Polynomial.X^β - Polynomial.C ζ : ℂ[X]) := by
    apply Polynomial.dvd_iff_isRoot.mpr
    simp [Polynomial.IsRoot,hζ]
  obtain ⟨Q,hQ⟩ := hdvd
  have hE : Polynomial.expand ℂ β L = L * Q := by
    simpa [L,map_sub,Polynomial.expand_X,Polynomial.expand_C] using hQ
  have hev : Q.eval ζ = (β : ℂ) * ζ^(β-1) := by
    have H := congrArg (fun p : ℂ[X] => p.derivative.eval ζ) hQ
    simpa [L,Polynomial.derivative_mul,Polynomial.derivative_X_pow] using H.symm
  have hQne : Q.eval ζ ≠ 0 := by
    rw [hev]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hβ.ne') (pow_ne_zero _ hζ0)
  have he (i : ι) : T i * K =
      ∑ j : Fin β, Polynomial.X^j.val * (Q^m * Polynomial.expand ℂ β (T (δ i j))) := by
    have HH := hstep i
    have hf (i : ι) : P i = L^m * T i := hfactor i
    simp only [hf,map_mul,map_pow,hE,mul_pow] at HH
    apply mul_left_cancel₀ (pow_ne_zero m hL)
    rw [Finset.mul_sum]
    rw [mul_assoc] at HH
    convert HH using 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  apply finite_state_eigenvalue_isIntegral _ (fun i => (T i).eval ζ) hT
    (fun _ (j : Fin β) => ζ^j.val) δ (fun _ j => hζint.pow j.val)
  intro i
  have HH := congrArg (fun p : ℂ[X] => p.eval ζ) (he i)
  simp only [Polynomial.eval_mul,Polynomial.eval_finsetSum,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.expand_eval,hζ] at HH
  rw [←hev]
  apply (div_mul_eq_mul_div _ _ _).trans
  apply (div_eq_iff (pow_ne_zero _ hQne)).mpr
  rw [mul_comm (K.eval ζ),HH,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

#print axioms mahler_leading_eigenvalue
end KiwiLean.P3a
