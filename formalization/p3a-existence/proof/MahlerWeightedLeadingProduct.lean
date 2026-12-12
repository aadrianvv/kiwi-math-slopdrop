import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace KiwiLean.P3a
open Polynomial

/-- Cancel the full common zero order in the weighted polynomial identity.
This reads off the exact power contributed by the weighted Mahler factors. -/
theorem weighted_mahler_leading_value {β : ℕ} (hβ : 0 < β) {ζ : ℂ}
    (hζ0 : ζ ≠ 0) (hζ1 : ζ ≠ 1) (hζ : ζ^β = ζ)
    (Q V W : ℂ[X]) (hQ0 : Q ≠ 0) (hV0 : V ≠ 0)
    (hcross : (1-Polynomial.X^β)*Q*Polynomial.expand ℂ β V =
      (1-Polynomial.X)*Polynomial.expand ℂ β Q*V*W) :
    W.eval ζ = (β:ℂ)^((V.rootMultiplicity ζ : ℤ)-(Q.rootMultiplicity ζ : ℤ)) := by
  let L : ℂ[X] := Polynomial.X - Polynomial.C ζ
  have hL : L ≠ 0 := Polynomial.X_sub_C_ne_zero ζ
  have hdvd : L ∣ (Polynomial.X^β - Polynomial.C ζ : ℂ[X]) := by
    apply Polynomial.dvd_iff_isRoot.mpr
    simp [Polynomial.IsRoot,hζ]
  obtain ⟨B,hB⟩ := hdvd
  have hE : Polynomial.expand ℂ β L = L * B := by
    simpa [L,map_sub,Polynomial.expand_X,Polynomial.expand_C] using hB
  have hζp : ζ^(β-1) = 1 := by
    apply mul_right_cancel₀ hζ0
    rw [←pow_succ,Nat.sub_add_cancel hβ,hζ,one_mul]
  have hev : B.eval ζ = (β : ℂ) := by
    have H := congrArg (fun p : ℂ[X] => p.derivative.eval ζ) hB
    simpa [L,Polynomial.derivative_mul,Polynomial.derivative_X_pow,hζp] using H.symm
  let s := Q.rootMultiplicity ζ
  let t := V.rootMultiplicity ζ
  obtain ⟨A,hA,hAn⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q hQ0 ζ
  obtain ⟨C,hC,hCn⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd V hV0 ζ
  change Q = L^s * A at hA
  change V = L^t * C at hC
  have hAn' : A.eval ζ ≠ 0 := fun h => hAn (Polynomial.dvd_iff_isRoot.mpr h)
  have hCn' : C.eval ζ ≠ 0 := fun h => hCn (Polynomial.dvd_iff_isRoot.mpr h)
  have hb : (β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hβ.ne'
  have he : (1-Polynomial.X^β)*A*(B^t*Polynomial.expand ℂ β C) =
      (1-Polynomial.X)*(B^s*Polynomial.expand ℂ β A)*C*W := by
    apply mul_left_cancel₀ (pow_ne_zero (s+t) hL)
    rw [hA,hC,map_mul,map_mul,map_pow,map_pow,hE,mul_pow,mul_pow] at hcross
    rw [pow_add]
    convert hcross using 1 <;> ring
  have H := congrArg (fun p : ℂ[X] => p.eval ζ) he
  simp only [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_one,Polynomial.expand_eval,hζ,hev] at H
  have hcancel : (β : ℂ)^t = (β : ℂ)^s * W.eval ζ := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hζ1)) hAn') hCn')
    convert H using 1 <;> ring
  change W.eval ζ = (β:ℂ)^((t:ℤ)-(s:ℤ))
  rw [zpow_sub₀ hb,zpow_natCast,zpow_natCast]
  apply (eq_div_iff (pow_ne_zero _ hb)).mpr
  rw [mul_comm]
  exact hcancel.symm

#print axioms weighted_mahler_leading_value
end KiwiLean.P3a
