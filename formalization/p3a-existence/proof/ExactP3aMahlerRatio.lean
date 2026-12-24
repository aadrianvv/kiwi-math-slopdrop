import FormalEulerRatioProduct

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 1300000

theorem valuationProduct_nsmul (S : Finset ℕ) (u : S→₀ℕ) (m : ℕ) :
    valuationProduct S (⇑(m • u)) = valuationProduct S (⇑u)^m := by
  unfold valuationProduct
  rw [←Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro p _
  simp only [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id]
  rw [mul_comm m,pow_mul]

theorem finite_packet_polynomial_constant_one (L : Multiset (ℕ×ℤ))
    (hL : ∀ a∈L,0<a.1) (s : Bool) :
    ((L.map (packetPolynomial · s)).prod).coeff 0=1 := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a L ih =>
    have hp : (packetPolynomial a s).coeff 0=1 := by
      change Polynomial.constantCoeff (packetPolynomial a s) = 1
      rw [packetPolynomial,map_pow,map_sub,map_one,map_pow,show Polynomial.constantCoeff (Polynomial.X:ℤ[X])=0 from Polynomial.coeff_X_zero,
        zero_pow (hL a (Multiset.mem_cons_self _ _)).ne',sub_zero,one_pow]
    simp only [Multiset.map_cons,Multiset.prod_cons,Polynomial.mul_coeff_zero,hp,one_mul]
    exact ih (fun b hb => hL b (Multiset.mem_cons_of_mem hb))

/-- The actual series of any normalized representing set obeys a rational
Mahler ratio at a positive power of its primitive common base. -/
theorem normalized_counts_have_rational_mahler_ratio {ι : Type*} [Fintype ι]
    (hd : 1 < Fintype.card ι) (w : ι→ℕ) (hw : ∀ i, 0<w i)
    (A : Set ℕ) (hA : 0∈A) (N c : ℕ) (hc : 0<c)
    (hcount : ∀ n≥N,repCount w A n=c) :
    ∃ (b m β : ℕ) (hβ : β≠0) (k : ι→ℕ) (P Q : ℤ[X]),
      1<b ∧ 0<m ∧ β=b^m ∧ (∃ i,k i=0) ∧ (∀ i,w i=b^k i) ∧
      P.coeff 0=1 ∧ Q.coeff 0=1 ∧
      (Q:PowerSeries ℤ)*characteristicSeries A =
        (P:PowerSeries ℤ)*PowerSeries.expand β hβ (characteristicSeries A) := by
  obtain ⟨B,hB,U₀,S,u,m,C,_,k,hU0,hAB,hS,_,_,hm,heS,hk0,_,hb,hwk,_,hC⟩ :=
    normalized_counts_Euler_ratio_clears hd w hw A hA N c hc hcount
  let β := valuationProduct S (⇑(m • u))
  have hβ : β≠0 := (valuationProduct_pos S hS (⇑(m • u))).ne'
  obtain ⟨L,hL,_,_,hPkt⟩ := valuation_binomial_difference_is_finite_packet
    S hS (m • u) C _ heS hC
  have H := quotient_unit_eq_finite_euler_product B hB β hβ L hL hPkt
  let V := (L.map (packetPolynomial · false)).prod
  let W := (L.map (packetPolynomial · true)).prod
  have hcross : (W:PowerSeries ℤ)*B =
      (V:PowerSeries ℤ)*PowerSeries.expand β hβ B := by
    conv_lhs => rw [H]
    rw [←mul_assoc,formal_packet_cross L hL]
  refine ⟨valuationProduct S (⇑u),m,β,hβ,k,V*U₀,W*(U₀.comp (Polynomial.X^β)),
    hb,hm,valuationProduct_nsmul S u m,hk0,hwk,?_,?_,?_⟩
  · rw [Polynomial.mul_coeff_zero,finite_packet_polynomial_constant_one L hL,hU0,mul_one]
  · rw [Polynomial.mul_coeff_zero,finite_packet_polynomial_constant_one L hL,one_mul]
    rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X,
      zero_pow hβ,←Polynomial.coeff_zero_eq_eval_zero,hU0]
  · rw [hAB,Polynomial.coe_mul,Polynomial.coe_mul,←poly_coe_expand U₀ hβ,map_mul]
    calc
      _ = ((U₀:PowerSeries ℤ)*PowerSeries.expand β hβ (U₀:PowerSeries ℤ)) * ((W:PowerSeries ℤ)*B) := by ring
      _ = _ := by rw [hcross]; ring

#print axioms normalized_counts_have_rational_mahler_ratio
end KiwiLean.P3a
