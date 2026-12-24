import PolydiscEvaluation
import EulerDenominatorUnit
namespace KiwiLean.P3a
open ArithmeticFunction
open scoped BigOperators

set_option maxHeartbeats 1500000 in
/-- The actual ordered-count hypothesis yields exact formal and complex
polydisc identities for the same valuation Euler series and packet. -/
theorem normalized_counts_Euler_polydisc_identity {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι→ℕ) (hw : ∀ i,0<w i) (A : Set ℕ) (hA : 0∈A)
    (N C : ℕ) (hc : 0<C) (hcount : ∀ n≥N,repCount w A n=C) :
    ∃ (B : PowerSeries ℤ) (hB : PowerSeries.constantCoeff B=1) (U : Polynomial ℤ)
      (S : Finset ℕ) (E : Multiset (ℕ×ℤ)),
      (E.map Prod.snd).sum = -1 ∧ U.coeff 0=1 ∧ characteristicSeries A = (U : PowerSeries ℤ)*B ∧
      (∀ p∈S,p.Prime) ∧ (∀ i,(w i).primeFactors⊆S) ∧
      (weightMvPolynomial S w : MvPowerSeries S ℤ) *
        eulerMvSeries S (integralEulerExponent (formalUnitOfSeries B hB)) =
        (packetMvPolynomial S E : MvPowerSeries S ℤ) ∧
      ∀ z : S→ℂ, (∀ p, ‖z p‖<1) →
        MvPolynomial.eval₂ (algebraMap ℤ ℂ) z (weightMvPolynomial S w) *
          polyDiscValue (eulerMvSeries S (integralEulerExponent (formalUnitOfSeries B hB))) z =
          MvPolynomial.eval₂ (algebraMap ℤ ℂ) z (packetMvPolynomial S E) := by
  classical
  obtain ⟨U,_,_,B,hB,E,hE,S,M,hU0,_,_,_,hQB,_,_,hSum,_,hS,hW,hES,he,_,hBound,_⟩ :=
    normalized_counts_bounded_euler w hw A hA N C hc hcount
  let e := integralEulerExponent (formalUnitOfSeries B hB)
  have heq := valuation_euler_ring_identity w hw S hS hW E hE hES e he
  refine ⟨B,hB,U,S,E,hSum,hU0,hQB,hS,hW,heq,?_⟩
  apply bounded_MvSeries_polydisc_identity _ _ _ M _ heq
  intro a
  change ‖(e (valuationProduct S a):ℂ)‖≤M
  rw [Complex.norm_intCast]
  exact hBound _

#print axioms normalized_counts_Euler_polydisc_identity
end KiwiLean.P3a
