import StablePrimeOrientedBinomial

namespace KiwiLean.P3a
open MvPolynomial
open scoped BigOperators

noncomputable def binomialDenom {σ : Type*} (L : Multiset (σ →₀ ℕ)) : MvPolynomial σ ℤ :=
  (L.map (fun a => (1-monomial a 1 : MvPolynomial σ ℤ))).prod

theorem divisor_to_binomial_product {σ : Type*} (T : Multiset (MvPolynomial σ ℤ))
    (hT : ∀ P∈T, ∃ a : σ→₀ℕ, a≠0 ∧ P∣(1-monomial a 1)) :
    ∃ L : Multiset (σ→₀ℕ), (∀ a∈L,a≠0) ∧ L.card=T.card ∧ T.prod∣binomialDenom L := by
  induction T using Multiset.induction_on with
  | empty => exact ⟨0,by simp,by simp,by simp⟩
  | cons P T ih =>
    obtain ⟨a,ha,hd⟩ := hT P (by simp)
    obtain ⟨L,hL,hcard,hD⟩ := ih (fun Q hQ => hT Q (Multiset.mem_cons_of_mem hQ))
    refine ⟨a::ₘL, ?_, by simp [hcard],?_⟩
    · intro b hb
      rcases Multiset.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact hL b hb
    · simpa [binomialDenom] using mul_dvd_mul hd hD

/-- Bounded integral rational formal power series admit a polynomial numerator
over a product of forward monomial binomials. -/
theorem bounded_integral_series_has_binomial_denominator {σ : Type*} [Fintype σ]
    (D Q : MvPolynomial σ ℤ) (F : MvPowerSeries σ ℤ) (M : ℝ)
    (hD : D≠0)
    (hM : ∀ a, ‖((MvPowerSeries.coeff a F:ℤ):ℂ)‖≤M)
    (h : (D : MvPowerSeries σ ℤ)*F=Q) :
    ∃ (L : Multiset (σ→₀ℕ)) (R : MvPolynomial σ ℤ),
      (∀ a∈L,a≠0) ∧ ((binomialDenom L : MvPolynomial σ ℤ):MvPowerSeries σ ℤ)*F=R := by
  classical
  let _ : GCDMonoid (MvPolynomial σ ℤ) := UniqueFactorizationMonoid.toGCDMonoid _
  obtain ⟨D',Q',hD',hQ',hG'⟩ := extract_gcd D Q
  have hG : gcd D Q≠0 := by intro e; exact hD (by rw [hD',e,zero_mul])
  have hd : D'≠0 := by intro e; exact hD (by rw [hD',e,mul_zero])
  have hf : (D' : MvPowerSeries σ ℤ)*F=Q' :=
    formal_cancel_polynomial_factor _ _ _ _ hG (by simpa only [←hD',←hQ'] using h)
  obtain ⟨T,hT,hTd⟩ := UniqueFactorizationMonoid.exists_prime_factors D' hd
  have hDiv (P : MvPolynomial σ ℤ) (hp : P∈T) : P∣D' :=
    (Multiset.dvd_prod hp).trans hTd.dvd
  have hB (P : MvPolynomial σ ℤ) (hp : P∈T) :
      ∃ a : σ→₀ ℕ, a≠0 ∧ P∣(1-monomial a 1) :=
    bounded_formal_denominator_prime_divides_binomial D' Q' P F M hM hf (hT P hp) (hDiv P hp)
      (fun he => (hT P hp).not_isUnit ((gcd_isUnit_iff_isRelPrime.mp hG') (hDiv P hp) he))
  obtain ⟨L,hL,_,hF⟩ := divisor_to_binomial_product T hB
  obtain ⟨V,hV⟩ := hTd.symm.dvd.trans hF
  refine ⟨L,V*Q',hL,?_⟩
  rw [hV,mul_comm D' V,MvPolynomial.coe_mul,mul_assoc,hf,MvPolynomial.coe_mul]

#print axioms bounded_integral_series_has_binomial_denominator
end KiwiLean.P3a
