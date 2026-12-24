import MahlerRadialMultiplierBound
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Analysis.Analytic.Polynomial

namespace KiwiLean.P3a
open Polynomial Filter

/-- At the least state root order, the normalized Mahler multiplier
obeys the sharp upper bound implied by the state's radial growth. -/
theorem factored_state_mahler_bound {β d m : ℕ} (hβ : 1 < β) (hd : 0 < d)
    {ζ : ℂ} (hζ1 : ‖ζ‖=1) (hζ : ζ^β = ζ)
    (F : ℂ → ℂ) (P T K : ℂ[X])
    (hP : P = (Polynomial.X - Polynomial.C ζ)^m * T) (hT : T.eval ζ ≠ 0)
    (hstate : ∀ z, ‖z‖<1 → P.eval (z^β) * F z = (P*K).eval z * F (z^β))
    (C : ℝ)
    (hnz : ∀ᶠ n in atTop, F (mahlerRadialOrbit β ζ n) ≠ 0)
    (hbound : ∀ᶠ n in atTop,
      (1-‖mahlerRadialOrbit β ζ n‖)*‖F (mahlerRadialOrbit β ζ n)‖^d ≤ C) :
    ‖K.eval ζ / (((β : ℂ) * ζ^(β-1))^m)‖ ≤ (β : ℝ)^((d : ℝ)⁻¹) := by
  let L : ℂ[X] := Polynomial.X - Polynomial.C ζ
  have hdvd : L ∣ (Polynomial.X^β - Polynomial.C ζ : ℂ[X]) := by
    apply Polynomial.dvd_iff_isRoot.mpr
    simp [Polynomial.IsRoot,hζ]
  obtain ⟨Q,hQ⟩ := hdvd
  have hev : Q.eval ζ = (β : ℂ) * ζ^(β-1) := by
    have H := congrArg (fun p : ℂ[X] => p.derivative.eval ζ) hQ
    simpa [L,Polynomial.derivative_mul,Polynomial.derivative_X_pow] using H.symm
  have hζ0 : ζ ≠ 0 := by
    intro h
    simp [h] at hζ1
  have hQne : Q.eval ζ ≠ 0 := by
    rw [hev]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hζ0)
  let H (z : ℂ) := (K.eval z * T.eval z) / (Q.eval z ^ m * T.eval (z^β))
  have hd0 : Q.eval ζ ^ m * T.eval (ζ^β) ≠ 0 := by
    rw [hζ]
    exact mul_ne_zero (pow_ne_zero _ hQne) hT
  have hdc : ContinuousAt (fun z : ℂ => Q.eval z ^ m * T.eval (z^β)) ζ :=
    (Q.continuous.continuousAt.pow _).mul (T.continuous.continuousAt.comp (continuousAt_id.pow _))
  have hH : ContinuousAt H ζ :=
    (K.continuous.continuousAt.mul T.continuous.continuousAt).div hdc hd0
  have hHval : H ζ = K.eval ζ / (((β : ℂ) * ζ^(β-1))^m) := by
    dsimp [H]
    rw [hζ,hev]
    field_simp
  rw [←hHval]
  apply radial_multiplier_bound hβ hd hζ1 F H hH C hnz ?_ hbound
  have hz : Tendsto (fun n : ℕ => mahlerRadialOrbit β ζ (n+1)) atTop (nhds ζ) :=
    (mahlerRadialOrbit_tendsto hβ ζ).comp (tendsto_add_atTop_nat 1)
  filter_upwards [(hdc.tendsto.comp hz).eventually_ne hd0] with n hn
  let z := mahlerRadialOrbit β ζ (n+1)
  have hz₁ : ‖z‖ < 1 := (mahlerRadialOrbit_gap hβ hζ1 (n+1)).1
  have hz₀ : (z-ζ)^m ≠ 0 := by
    apply pow_ne_zero m
    apply sub_ne_zero.mpr
    exact fun h => (ne_of_lt hz₁) (h ▸ hζ1)
  have he (z : ℂ) : z^β - ζ = (z-ζ)*Q.eval z := by
    have h := congrArg (fun p : ℂ[X] => p.eval z) hQ
    simpa [L] using h
  have hf := hstate z hz₁
  rw [Polynomial.eval_mul,hP,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,he z,mul_pow] at hf
  have hh : (Q.eval z ^ m * T.eval (z^β)) * F z = (K.eval z * T.eval z) * F (z^β) := by
    apply mul_left_cancel₀ hz₀
    convert hf using 1 <;> ring
  change F z = H z * F (mahlerRadialOrbit β ζ n)
  rw [←mahlerRadialOrbit_pow (by omega : 0 < β) hζ n]
  change F z = H z * F (z^β)
  dsimp only [H]
  change Q.eval z ^ m * T.eval (z^β) ≠ 0 at hn
  rw [div_mul_eq_mul_div]
  exact (eq_div_iff hn).mpr ((mul_comm _ _).trans hh)

#print axioms factored_state_mahler_bound
end KiwiLean.P3a
