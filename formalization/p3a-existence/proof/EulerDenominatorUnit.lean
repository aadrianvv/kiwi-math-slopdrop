import ValuationPolynomialMass
import PolynomialDenominatorDivisibility
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
namespace KiwiLean.P3a
open ArithmeticFunction
open scoped BigOperators

theorem formal_cancel_polynomial_factor {σ : Type*}
    (G D K : MvPolynomial σ ℤ) (F : MvPowerSeries σ ℤ) (hG : G≠0)
    (h : ((G*D : MvPolynomial σ ℤ):MvPowerSeries σ ℤ)*F =
       ((G*K : MvPolynomial σ ℤ):MvPowerSeries σ ℤ)) :
    (D : MvPowerSeries σ ℤ)*F = K := by
  rw [MvPolynomial.coe_mul,MvPolynomial.coe_mul,mul_assoc] at h
  exact mul_left_cancel₀ (MvPolynomial.coe_eq_zero_iff.not.mpr hG) h

/-- All prime factors surviving cancellation in an integral formal
quotient have unit constant term. -/
theorem reduced_formal_denominator_prime_constant_unit {σ : Type*} [Finite σ]
    (D K V : MvPolynomial σ ℤ) (F : MvPowerSeries σ ℤ)
    (h : (D : MvPowerSeries σ ℤ)*F=K) (hV : Prime V) (hdl : V∣D) (hn : ¬V∣K) :
    IsUnit (MvPolynomial.constantCoeff V) := by
  obtain ⟨W,rfl⟩ := hdl
  rw [MvPolynomial.coe_mul,mul_assoc] at h
  exact formal_denominator_prime_constant_unit V K hV hn
    ((W : MvPowerSeries σ ℤ)*F) h

/-- In particular, every prime factor of the weight polynomial whose
evaluation at all ones is not a unit survives and has constant term ±1. -/
theorem weight_factor_constant_unit {ι : Type*} [Fintype ι]
    (w : ι→ℕ) (hw : ∀ i,0<w i) (S : Finset ℕ) (hS : ∀ p∈S,p.Prime)
    (hW : ∀ i,(w i).primeFactors⊆S) (E : Multiset (ℕ×ℤ))
    (hE : ∀ a∈E,0<a.1) (hES : ∀ a∈E,a.1.primeFactors⊆S) (e : ArithmeticFunction ℤ)
    (he : (∑ i, divisorDelta (w i) (hw i).ne' 1) * e = eulerPacket E hE)
    (hs : (E.map Prod.snd).sum = -1)
    (V : MvPolynomial S ℤ) (hV : Prime V) (hd : V∣weightMvPolynomial S w)
    (h1 : ¬IsUnit (MvPolynomial.eval (fun _ : S => (1:ℤ)) V)) :
    IsUnit (MvPolynomial.constantCoeff V) :=
  reduced_formal_denominator_prime_constant_unit _ _ V _
    (valuation_euler_ring_identity w hw S hS hW E hE hES e he) hV hd
    (fun h => h1 (packetMvPolynomial_dvd_eval_one_unit S E hs V h))

#print axioms reduced_formal_denominator_prime_constant_unit
#print axioms weight_factor_constant_unit
end KiwiLean.P3a
