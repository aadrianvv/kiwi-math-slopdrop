import EulerBinomialDenominator
import ExactEulerSparsity

namespace KiwiLean.P3a

theorem normalized_counts_Euler_binomial_denominator {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι→ℕ) (hw : ∀ i,0<w i) (A : Set ℕ) (hA : 0∈A)
    (N C : ℕ) (hc : 0<C) (hcount : ∀ n≥N,repCount w A n=C) :
    ∃ (B : PowerSeries ℤ) (hB : PowerSeries.constantCoeff B=1) (U : Polynomial ℤ)
      (S : Finset ℕ) (L : Multiset (S→₀ℕ)) (P : MvPolynomial S ℤ),
      U.coeff 0=1 ∧ characteristicSeries A = (U : PowerSeries ℤ)*B ∧
      (∀ p∈S,p.Prime) ∧ (∀ i,(w i).primeFactors⊆S) ∧ (∀ a∈L,a≠0) ∧
      (∀ n, ¬n.primeFactors⊆S → integralEulerExponent (formalUnitOfSeries B hB) n=0) ∧
      ((binomialDenom L : MvPolynomial S ℤ):MvPowerSeries S ℤ)*
        eulerMvSeries S (integralEulerExponent (formalUnitOfSeries B hB))=P := by
  classical
  obtain ⟨U,R,H,B,hB,E,hE,S,M,hU0,_,_,_,hQB,_,_,_,_,hS,hW,hES,he,heS,hM,_⟩ :=
    normalized_counts_bounded_euler w hw A hA N C hc hcount
  let e := integralEulerExponent (formalUnitOfSeries B hB)
  have heq := valuation_euler_ring_identity w hw S hS hW E hE hES e he
  have hn : weightMvPolynomial S w≠0 := by
    intro hn
    have H := weightMvPolynomial_eval_one S w
    rw [hn,map_zero] at H
    exact (by positivity : (0:ℤ)<Fintype.card ι).ne H
  have hMb (a : S→₀ ℕ) : ‖((MvPowerSeries.coeff a (eulerMvSeries S e):ℤ):ℂ)‖≤M := by
    change ‖((e (valuationProduct S a):ℤ):ℂ)‖≤M
    simpa [Complex.norm_intCast] using hM (valuationProduct S a)
  obtain ⟨L,P,hL,hP⟩ := bounded_integral_series_has_binomial_denominator _ _ _ M hn hMb heq
  exact ⟨B,hB,U,S,L,P,hU0,hQB,hS,hW,hL,heS,hP⟩

#print axioms normalized_counts_Euler_binomial_denominator
end KiwiLean.P3a
