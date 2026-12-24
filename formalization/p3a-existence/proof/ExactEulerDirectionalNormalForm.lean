import ExactEulerRaySeries
import GroupedRayReducedNormalForm
import EqualStepRayPacket

namespace KiwiLean.P3a
open ArithmeticFunction MvPowerSeries
open scoped BigOperators

/-- All grouped directional data for the exact normalized Euler series of
an eventual positive-constant ordered representation function. -/
theorem normalized_counts_Euler_directional_normal_form {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι→ℕ) (hw : ∀ i,0<w i) (A : Set ℕ) (hA : 0∈A)
    (N C : ℕ) (hc : 0<C) (hcount : ∀ n≥N,repCount w A n=C) :
    ∃ (B : PowerSeries ℤ) (hB : PowerSeries.constantCoeff B=1) (U₀ : Polynomial ℤ)
      (S : Finset ℕ) (Q E₀ : MvPolynomial S ℤ)
      (U : Finset (S→₀ℕ)) (m : ℕ) (G : (S→₀ℕ)→MvPowerSeries S ℤ)
      (P d n : (S→₀ℕ)→MvPolynomial S ℤ),
      U₀.coeff 0=1 ∧ characteristicSeries A = (U₀ : PowerSeries ℤ)*B ∧
      (∀ p∈S,p.Prime) ∧ (∀ i,(w i).primeFactors⊆S) ∧
      (∀ k, ¬k.primeFactors⊆S → integralEulerExponent (formalUnitOfSeries B hB) k=0) ∧
      (let E := eulerMvSeries S (integralEulerExponent (formalUnitOfSeries B hB))
       E=(E₀:MvPowerSeries S ℤ)+∑ u∈U,G u) ∧
      0<m ∧ (∀ u∈U,u≠0 ∧ Finset.univ.gcd (fun i => u i)=1) ∧
      (∀ u∈U,∀ r : S, 0<u r → directionProjectionRing u r (P u)=0 ∧
        G u=∑ a∈(P u).support,weightedEulerRay a (m • u) ((P u).coeff a)) ∧
      (∀ u∈U, (d u:MvPowerSeries S ℤ)*G u=n u ∧
        d u∣rayGeometricPoly u m ∧ 0<MvPolynomial.eval (fun _ => (1:ℤ)) (d u)) ∧
      (∏ u∈U,MvPolynomial.eval (fun _ => (1:ℤ)) (d u))=(Fintype.card ι:ℤ) ∧
      ((∏ u∈U,d u)∣weightMvPolynomial S w) ∧
      ((weightMvPolynomial S w : MvPowerSeries S ℤ) *
        eulerMvSeries S (integralEulerExponent (formalUnitOfSeries B hB))=Q) ∧
      MvPolynomial.eval (fun _ => (1:ℤ)) Q= -1 ∧
      (∃ f : (S→ℕ)→ℝ, (∀ v, -((Fintype.card ι : ℝ)⁻¹)≤f v) ∧
        ∀ v, (∑ i,f (v-valuationVector S (w i))) = (polynomialOrthantTail v Q:ℝ)) := by
  obtain ⟨B,hB,U₀,S,R,Q,hU,hAB,hS,hwS,heS,hW,hQone,hRad,he⟩ :=
    normalized_counts_Euler_ray_series w hw A hA N C hc hcount
  let e := integralEulerExponent (formalUnitOfSeries B hB)
  obtain ⟨E₀,U,m,G,P,hm,hU',hs,hG⟩ := finite_raySeries_grouped R
    (fun p => Finsupp.equivFunOnFinite.symm p.1) (fun p => Finsupp.equivFunOnFinite.symm p.2)
    (fun p => e (valuationProduct S p.1))
  have hs' := he.trans hs
  obtain ⟨d,n,hDn,hprod,hdiv⟩ := finite_raySeries_reduced_directions S w _
    Q hW hQone U m hm hU' E₀ G P hs' hG
  exact ⟨B,hB,U₀,S,Q,E₀,U,m,G,P,d,n,hU,hAB,hS,hwS,heS,hs',hm,hU',
    equal_step_directional_ray_packet S w _ Q hW U m hm hU' E₀ G P hs' hG,
    hDn,hprod,hdiv,hW,hQone,hRad⟩

#print axioms normalized_counts_Euler_directional_normal_form
end KiwiLean.P3a
