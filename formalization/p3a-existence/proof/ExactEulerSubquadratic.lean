import ValuationSubquadratic
import ExactEulerBinomialDenominator
import ValuationPolynomialMass
import PolynomialOrthantTail

namespace KiwiLean.P3a
open ArithmeticFunction
open scoped BigOperators

set_option maxHeartbeats 1500000 in
/-- The actual normalized Euler exponent array associated to eventual positive
constant representation counts has subquadratic support in valuation balls. -/
theorem normalized_counts_Euler_subquadratic {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι→ℕ) (hw : ∀ i,0<w i) (A : Set ℕ) (hA : 0∈A)
    (N C : ℕ) (hc : 0<C) (hcount : ∀ n≥N,repCount w A n=C) :
    ∃ (B : PowerSeries ℤ) (hB : PowerSeries.constantCoeff B=1) (U : Polynomial ℤ)
      (S : Finset ℕ) (L : Multiset (S→₀ℕ)) (P Q : MvPolynomial S ℤ),
      U.coeff 0=1 ∧ characteristicSeries A = (U : PowerSeries ℤ)*B ∧
      (∀ p∈S,p.Prime) ∧ (∀ i,(w i).primeFactors⊆S) ∧ (∀ a∈L,a≠0) ∧
      (∀ n, ¬n.primeFactors⊆S → integralEulerExponent (formalUnitOfSeries B hB) n=0) ∧
      ((binomialDenom L : MvPolynomial S ℤ):MvPowerSeries S ℤ)*
        eulerMvSeries S (integralEulerExponent (formalUnitOfSeries B hB))=P ∧
      (weightMvPolynomial S w : MvPowerSeries S ℤ)*
        eulerMvSeries S (integralEulerExponent (formalUnitOfSeries B hB))=Q ∧
      MvPolynomial.eval (fun _ => (1:ℤ)) Q= -1 ∧
      (∃ f : (S→ℕ)→ℝ, (∀ v, -((Fintype.card ι : ℝ)⁻¹)≤f v) ∧
        ∀ v, (∑ i,f (v-valuationVector S (w i))) = (polynomialOrthantTail v Q:ℝ)) ∧
      (∃ J : ℝ, ∀ n, |(integralEulerExponent (formalUnitOfSeries B hB) n:ℝ)|≤J) ∧
      (∀ ε : ℝ, 0<ε → ∃ T₀ : ℕ, ∀ T≥T₀, ∀ F : Finset (S→ℕ),
        (∀ v∈F, (∑ p,v p)≤T ∧ integralEulerExponent (formalUnitOfSeries B hB) (valuationProduct S v)≠0) →
        (F.card:ℝ)≤ε*((T:ℝ)+1)^2) := by
  classical
  obtain ⟨U,R,H,B,hB,E,hE,S,M,hU0,hR0,_,hH0,hQB,hH,hEr,hEt,hM,hS,hW,hES,he,heS,heM,hRad⟩ :=
    normalized_counts_bounded_euler w hw A hA N C hc hcount
  let e := integralEulerExponent (formalUnitOfSeries B hB)
  obtain ⟨G,_,hG,hGb⟩ := disc_log_has_euler_coefficients w hw R E hE hEr e he H hH0
    (fun z hz => ⟨(hH z hz).1,(hH z hz).2.1⟩) (fun z hz => (hH z hz).2.2.2)
  obtain ⟨r,K,D,_,hr,hK,hD,hbound⟩ := reduced_quotient_log_envelope w hw A U R H hU0 hR0
    (fun z hz => (hH z hz).2.1) (fun z hz => (hH z hz).2.2.1) (fun z hz => (hH z hz).2.2.2)
  have heN (n : ℕ) : ‖(e n:ℂ)‖≤M := by simpa [e,Complex.norm_intCast] using heM n
  have hsmall := smooth_disc_log_subquadratic e S hS M r K D hM heN heS hGb
    (fun z hz => (hG z hz).1.continuousAt.continuousWithinAt) hr hK hD
    (fun z hz hzz => by rw [(hG z hzz).2.2]; exact hbound z hz hzz)
  have H := valuation_euler_support_subquadratic e S hS (smooth_euler_subquadratic_support e S hS hsmall)
  have heq := valuation_euler_ring_identity w hw S hS hW E hE hES e he
  have hn : weightMvPolynomial S w≠0 := by
    intro hn
    have H := weightMvPolynomial_eval_one S w
    rw [hn,_root_.map_zero] at H
    exact (by positivity : (0:ℤ)<Fintype.card ι).ne H
  have hMb (a : S→₀ ℕ) : ‖((MvPowerSeries.coeff a (eulerMvSeries S e):ℤ):ℂ)‖≤M := by
    change ‖((e (valuationProduct S a):ℤ):ℂ)‖≤M
    exact heN _
  obtain ⟨L,P,hL,hP⟩ := bounded_integral_series_has_binomial_denominator _ _ _ M hn hMb heq
  refine ⟨B,hB,U,S,L,P,packetMvPolynomial S E,hU0,hQB,hS,hW,hL,heS,hP,heq,?_,?_,⟨M,?_⟩,H⟩
  · rwa [packetMvPolynomial_eval_one]
  · obtain ⟨f,hf,hs⟩ := hRad
    refine ⟨f,hf,fun v => ?_⟩
    rw [polynomialOrthantTail_packet]
    change _ = (Int.castRingHom ℝ) ((E.map (fun a => if v≤valuationVector S a.1 then a.2 else 0)).sum)
    rw [map_multiset_sum]
    rw [Multiset.map_map]
    rw [hs v]
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    dsimp only [Function.comp_apply]
    split_ifs <;> simp
  · intro n
    simpa only [e,Complex.norm_intCast,Int.cast_abs] using heN n

#print axioms normalized_counts_Euler_subquadratic
end KiwiLean.P3a
