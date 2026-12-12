import ExactP3aMahlerRatio
import MahlerCyclotomicClearing
import EulerPacketCoprimeTail
import MahlerFiniteKernel

namespace KiwiLean.P3a
open PowerSeries Polynomial MvPowerSeries
open scoped BigOperators Classical
set_option maxHeartbeats 1500000

theorem finite_euler_ratio_to_polynomial_mahler (B : ℤ⟦X⟧)
    (hB : PowerSeries.constantCoeff B=1) (β : ℕ) (hβ : 0<β)
    (L : Multiset (ℕ×ℤ)) (hL : ∀ a∈L,0<a.1)
    (hzero : ∀ n>0,n.Coprime β → (L.map (fun a => if n∣a.1 then a.2 else 0)).sum=0)
    (hBprod : B = (↑(L.map formalEulerFactor).prod : ℤ⟦X⟧) * PowerSeries.expand β hβ.ne' B) :
    ∃ (V K : ℤ[X]) (G : (ℤ⟦X⟧)ˣ), V.coeff 0=1 ∧
      PowerSeries.constantCoeff (G:ℤ⟦X⟧)=1 ∧ B=(V:ℤ⟦X⟧)*(G:ℤ⟦X⟧) ∧
      (G:ℤ⟦X⟧)=(K:ℤ⟦X⟧)*PowerSeries.expand β hβ.ne' (G:ℤ⟦X⟧) := by
  obtain ⟨D,N,Q,Z,f,g,hD,hN,hQ,_,hQr,hZ,hOrder⟩ :=
    finite_euler_ratio_reduced_cyclotomic_factors L hL
  have H : ((L.map (packetPolynomial · true)).prod:ℤ[X]) * B =
      ((L.map (packetPolynomial · false)).prod:ℤ[X])*PowerSeries.expand β hβ.ne' B := by
    conv_lhs => rw [hBprod]
    rw [←mul_assoc,formal_packet_cross L hL]
  have hdiv : (Q:ℤ⟦X⟧)*B=(N:ℤ⟦X⟧)*PowerSeries.expand β hβ.ne' B := by
    apply mul_left_cancel₀ (show (Z:ℤ⟦X⟧)≠0 by exact_mod_cast hZ)
    rw [hN,hQ,Polynomial.coe_mul,Polynomial.coe_mul,mul_assoc,mul_assoc] at H
    exact H
  obtain ⟨V,J,hV,hC⟩ := clear_cyclotomic_mahler_denominator β hβ D g hD
    (fun n hn hc => (hOrder n (hzero n (hD n hn) hc)).2)
  rw [←hQr] at hC
  let G := formalUnitOfSeries B hB / polyFormalUnit V hV
  have hVG : B=(V:ℤ⟦X⟧)*(G:ℤ⟦X⟧) := by
    have H := congrArg (fun x : (ℤ⟦X⟧)ˣ => (x:ℤ⟦X⟧))
      (show formalUnitOfSeries B hB = polyFormalUnit V hV * G by simp [G])
    simpa only [Units.val_mul,coe_formalUnitOfSeries,coe_polyFormalUnit] using H
  have hGc : PowerSeries.constantCoeff (G:ℤ⟦X⟧)=1 := by
    have H := congrArg (PowerSeries.constantCoeff (R:=ℤ)) hVG
    rw [map_mul,hB,Polynomial.constantCoeff_coe,hV,one_mul] at H
    exact H.symm
  have hVβ : PowerSeries.expand β hβ.ne' (V:ℤ⟦X⟧) = (V*(Q*J):ℤ[X]) := by
    rw [poly_coe_expand V hβ.ne',hC]
  have hQ0 : Q.coeff 0=1 := by
    rw [hQr]
    change Polynomial.constantCoeff (∏ n∈D, normalizedCyclotomic n ^ g n)=1
    rw [map_prod,Finset.prod_eq_one]
    intro n hn
    rw [map_pow,show Polynomial.constantCoeff (normalizedCyclotomic n)=1 from
      normalizedCyclotomic_coeff_zero n (hD n hn),one_pow]
  have hQV : (Q:ℤ⟦X⟧)*(V:ℤ⟦X⟧) ≠ 0 := by
    apply mul_ne_zero <;> intro H
    · have h := congrArg (PowerSeries.coeff (R:=ℤ) 0) H
      rw [Polynomial.coeff_coe,hQ0,_root_.map_zero] at h
      exact one_ne_zero h
    · have h := congrArg (PowerSeries.coeff (R:=ℤ) 0) H
      rw [Polynomial.coeff_coe,hV,_root_.map_zero] at h
      exact one_ne_zero h
  refine ⟨V,N*J,G,hV,hGc,hVG,?_⟩
  apply mul_left_cancel₀ hQV
  rw [hVG,map_mul,hVβ,Polynomial.coe_mul,Polynomial.coe_mul] at hdiv
  rw [Polynomial.coe_mul]
  linear_combination hdiv

theorem normalized_counts_have_polynomial_mahler_form {ι : Type*} [Fintype ι]
    (hd : 1<Fintype.card ι) (w : ι→ℕ) (hw : ∀ i,0<w i)
    (A : Set ℕ) (hA : 0∈A) (N c : ℕ) (hc : 0<c)
    (hcount : ∀ n≥N,repCount w A n=c) :
    ∃ (b m β : ℕ) (hβ : 1<β) (k : ι→ℕ) (M K : ℤ[X]) (G : (ℤ⟦X⟧)ˣ),
      1<b ∧ 0<m ∧ β=b^m ∧ (∃ i,k i=0) ∧ (∀ i,w i=b^k i) ∧
      M.coeff 0=1 ∧ PowerSeries.constantCoeff (G:ℤ⟦X⟧)=1 ∧
      characteristicSeries A=(M:ℤ⟦X⟧)*(G:ℤ⟦X⟧) ∧
      (G:ℤ⟦X⟧)=(K:ℤ⟦X⟧)*PowerSeries.expand β (by omega) (G:ℤ⟦X⟧) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (Nat.zero_lt_one.trans hd)
  obtain ⟨B,hB,U₀,S,u,m,C,Q,k,hU0,hAB,hS,_,_,hm,heS,hk0,hk,hb,hwk,hQ,hC⟩ :=
    normalized_counts_Euler_ratio_clears hd w hw A hA N c hc hcount
  let b := valuationProduct S (⇑u)
  let β := valuationProduct S (⇑(m • u))
  have he : β=b^m := valuationProduct_nsmul S u m
  have hβ : 1<β := he.symm ▸ one_lt_pow₀ hb hm.ne'
  have hβp : 0<β := Nat.zero_lt_one.trans hβ
  obtain ⟨L,hL,hLs,hLC,hPkt⟩ := valuation_binomial_difference_is_finite_packet
    S hS (m • u) C _ heS hC
  have hz := cleared_euler_polynomial_erases_to_zero S u m w k hk _ C Q hC hQ
  have hzero (n : ℕ) (hn : 0<n) (hcop : n.Coprime β) :
      (L.map (fun a => if n∣a.1 then a.2 else 0)).sum=0 := by
    have hdvd : b∣β := by rw [he]; exact dvd_pow_self b hm.ne'
    exact coprime_order_euler_packet_tail_zero S hS u C L hL hLs hLC hz n hn (hcop.of_dvd_right hdvd)
  have HB := quotient_unit_eq_finite_euler_product B hB β hβp.ne' L hL hPkt
  obtain ⟨V,K,G,hV,hG,hB',hK⟩ := finite_euler_ratio_to_polynomial_mahler B hB β hβp L hL hzero HB
  exact ⟨b,m,β,hβ,k,U₀*V,K,G,hb,hm,he,hk0,hwk,
    by rw [Polynomial.mul_coeff_zero,hU0,hV,mul_one],hG,
    by rw [hAB,hB',Polynomial.coe_mul,mul_assoc],hK⟩

#print axioms normalized_counts_have_polynomial_mahler_form
end KiwiLean.P3a
