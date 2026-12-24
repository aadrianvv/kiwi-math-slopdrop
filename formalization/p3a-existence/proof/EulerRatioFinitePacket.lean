import ExactEulerRationalRatio

namespace KiwiLean.P3a
open ArithmeticFunction MvPowerSeries
open scoped BigOperators Classical
set_option maxHeartbeats 1300000

/-- Transport the finite difference in prime coordinates back to the exact
Dirichlet shift of the integral Euler exponents. -/
theorem valuation_binomial_difference_is_finite_packet
    (S : Finset ℕ) (hS : ∀ p∈S,p.Prime)
    (u : S→₀ℕ) (C : MvPolynomial S ℤ) (e : ArithmeticFunction ℤ)
    (he : ∀ n, ¬n.primeFactors⊆S → e n=0)
    (hC : (rayBinomial u : MvPowerSeries S ℤ) * eulerMvSeries S e=C) :
    ∃ (L : Multiset (ℕ×ℤ)) (hL : ∀ a∈L,0<a.1),
      let d := valuationProduct S (⇑u)
      (∀ a∈L,a.1.primeFactors⊆S) ∧ packetMvPolynomial S L=C ∧
        e - divisorDelta d (valuationProduct_pos S hS (⇑u)).ne' 1 * e=eulerPacket L hL := by
  classical
  let d := valuationProduct S (⇑u)
  have hd : 0<d := valuationProduct_pos S hS (⇑u)
  let L : Multiset (ℕ×ℤ) := C.support.val.map (fun v : S→₀ℕ => (valuationProduct S (⇑v), C.coeff v))
  have hL (a : ℕ×ℤ) (ha : a∈L) : 0<a.1 := by
    obtain ⟨v,_,rfl⟩ := Multiset.mem_map.mp ha
    exact valuationProduct_pos S hS (⇑v)
  have hLs (a : ℕ×ℤ) (ha : a∈L) : a.1.primeFactors⊆S := by
    obtain ⟨v,_,rfl⟩ := Multiset.mem_map.mp ha
    exact valuationProduct_primeFactors S hS (⇑v)
  have hEq : packetMvPolynomial S L = C := by
    unfold packetMvPolynomial L
    rw [Multiset.map_map]
    change (∑ v∈C.support,MvPolynomial.monomial (valuationMonomial S
      (valuationProduct S (⇑v))) (C.coeff v)) = C
    have H (v : S→₀ℕ) : valuationMonomial S (valuationProduct S (⇑v))=v := by
      ext p
      rw [valuationMonomial_apply,valuationProduct_vector_self S hS (⇑v)]
    simp_rw [H]
    exact (MvPolynomial.as_sum C).symm
  refine ⟨L,hL,hLs,hEq,?_⟩
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  change e n - (divisorDelta d hd.ne' 1 * e) n = eulerPacket L hL n
  by_cases hnS : n.primeFactors⊆S
  · let v := valuationMonomial S n
    have hv (p : S) : v p = valuationVector S n p := valuationMonomial_apply S n p
    have hvn : valuationProduct S (⇑v) = n := by
      rw [show (⇑v : S→ℕ)=valuationVector S n from funext hv]
      exact valuationProduct_vector S hn.ne' hnS
    have hdvd : d∣n ↔ u≤v := by
      rw [valuationProduct_dvd_iff S hS (⇑u) hn]
      exact ⟨fun h p => by rw [hv]; exact h p,fun h p => by rw [←hv]; exact h p⟩
    have H := congrArg (MvPowerSeries.coeff v) hC
    rw [←hEq,eulerPacketMvCoeff S hS L hL hLs v,hvn] at H
    have Hbin : (rayBinomial u : MvPowerSeries S ℤ) = 1 - MvPowerSeries.monomial u 1 := by
      change (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial S ℤ →+* MvPowerSeries S ℤ)
        (1 - MvPolynomial.monomial u 1) = _
      rw [map_sub,map_one]
      exact congrArg (1 - ·) (MvPolynomial.coe_monomial u 1)
    rw [Hbin,sub_mul,one_mul,map_sub,MvPowerSeries.coeff_monomial_mul,one_mul] at H
    change e (valuationProduct S (⇑v)) - (if u≤v then e (valuationProduct S (⇑(v-u))) else 0)
      = eulerPacket L hL n at H
    rw [hvn] at H
    rw [divisorDelta_mul,one_mul]
    by_cases h : d∣n
    · have h' := hdvd.mp h
      rw [ite_eq_left h,ite_eq_left h'] at *
      have hp : valuationProduct S (⇑(v-u)) = n/d := by
        have hh : (⇑(v-u) : S→ℕ) = (⇑v : S→ℕ) - valuationVector S d := by
          funext p
          rw [Finsupp.tsub_apply]
          simp only [Pi.sub_apply,show valuationVector S d=(⇑u : S→ℕ) from
            valuationProduct_vector_self S hS (⇑u)]
        rw [hh,←valuationProduct_div_gcd S hS (⇑v) hd,hvn,Nat.gcd_eq_right h]
      rwa [hp] at H
    · rw [ite_eq_right h]
      rwa [ite_eq_right (fun h' => h (hdvd.mpr h'))] at H
  · rw [he _ hnS,divisorDelta_mul,one_mul]
    have hR : eulerPacket L hL n = 0 := by
      rw [eulerPacket_apply]
      have h := Multiset.map_congr rfl (fun (a : ℕ×ℤ) ha => show
        (if n=a.1 then a.2 else 0) = (0:ℤ) from ite_eq_right (fun hh => hnS (by rw [hh];exact hLs a ha)))
      rw [h]
      simp
    rw [hR]
    by_cases h : d∣n
    · rw [ite_eq_left h]
      have hns : ¬(n/d).primeFactors⊆S := by
        intro hsub
        apply hnS
        have hp : d*(n/d)=n := Nat.mul_div_cancel' h
        have hnd : n/d≠0 := (Nat.div_pos (Nat.le_of_dvd hn h) hd).ne'
        rw [←hp,Nat.primeFactors_mul hd.ne' hnd,Finset.union_subset_iff]
        exact ⟨valuationProduct_primeFactors S hS (⇑u),hsub⟩
      rw [he _ hns,sub_zero]
    · rw [ite_eq_right h,sub_zero]

#print axioms valuation_binomial_difference_is_finite_packet
end KiwiLean.P3a
