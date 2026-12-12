import BinomialFactorGrade

namespace KiwiLean.P3a
open LaurentPolynomial
open scoped BigOperators

theorem signedGrade_nonpositive_of_homogeneous_dvd {σ : Type*} [Fintype σ]
    (w : σ→ℤ) (W₀ : MvPolynomial σ ℤ)
    (hu : ∀ a ∈ W₀.support, signedSplineDegree w a=0)
    (P : MvPolynomial σ ℤ) (hP : MvPolynomial.constantCoeff P≠0)
    (hdiv : P∣W₀) (hW₀ : MvPolynomial.constantCoeff W₀≠0)
    (a : σ→₀ℕ) (ha : a∈P.support) : signedSplineDegree w a≤0 := by
  classical
  obtain ⟨Q,hQ⟩ := hdiv
  have hQ0 : MvPolynomial.constantCoeff Q≠0 := by
    intro h
    apply hW₀
    rw [hQ,map_mul,h,mul_zero]
  let V := laurentTag w P
  let W := laurentTag w Q
  let D : ℤ→WithBot ℤ := fun i => (i : WithBot ℤ)
  have hV0 : V.coeff 0≠0 := laurentTag_coeff_zero_ne w P hP
  have hW0 : W.coeff 0≠0 := laurentTag_coeff_zero_ne w Q hQ0
  have hVn : V≠0 := fun h => hV0 (by rw [h]; simp)
  have hWn : W≠0 := fun h => hW0 (by rw [h]; simp)
  have hw : laurentTag w W₀ = C W₀ := by
    conv_lhs => rw [MvPolynomial.as_sum W₀]
    conv_rhs => rw [MvPolynomial.as_sum W₀]
    rw [map_sum,map_sum]
    exact Finset.sum_congr rfl fun a ha => by
      rw [laurentTag_monomial,hu a ha,T_zero,mul_one]
  have hvw : V*W=C W₀ := by
    change laurentTag w P * laurentTag w Q = _
    rw [←map_mul,←hQ,hw]
  obtain ⟨v,hv,hv'⟩ := AddMonoidAlgebra.exists_supDegree_mem_support D hVn
  obtain ⟨x,hx,hx'⟩ := AddMonoidAlgebra.exists_supDegree_mem_support D hWn
  have H (i : ℤ) (hi : i∈V.coeff.support) : i≤v := by
    have he : D i≤V.supDegree D := Finset.le_sup hi
    rw [hv'] at he
    exact WithBot.coe_le_coe.mp he
  have J (i : ℤ) (hi : i∈W.coeff.support) : i≤x := by
    have he : D i≤W.supDegree D := Finset.le_sup hi
    rw [hx'] at he
    exact WithBot.coe_le_coe.mp he
  have He := laurent_coeff_at_sum_of_max V W v x hv hx H J
  have hn : (V*W).coeff (v+x)≠0 := by
    rw [He]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hv) (Finsupp.mem_support_iff.mp hx)
  have hs : v+x=0 := by
    by_contra ht
    apply hn
    rw [hvw]
    change (Finsupp.single 0 _ : ℤ →₀ MvPolynomial σ ℤ) (v+x)=0
    exact Finsupp.single_eq_of_ne ht
  have h0 := J 0 (Finsupp.mem_support_iff.mpr hW0)
  have hv0 : v≤0 := by omega
  have hc : V.coeff (signedSplineDegree w a)≠0 := by
    intro h
    have Ha := laurentTag_coeff_coeff w P a (signedSplineDegree w a)
    rw [show (laurentTag w P).coeff _=0 from h,ite_eq_left rfl] at Ha
    exact MvPolynomial.mem_support_iff.mp ha (by simpa using Ha.symm)
  exact (H _ (Finsupp.mem_support_iff.mpr hc)).trans hv0

theorem signedGrade_zero_of_homogeneous_dvd {σ : Type*} [Fintype σ]
    (w : σ→ℤ) (W₀ : MvPolynomial σ ℤ)
    (hu : ∀ a ∈ W₀.support, signedSplineDegree w a=0)
    (P : MvPolynomial σ ℤ) (hP : MvPolynomial.constantCoeff P≠0)
    (hdiv : P∣W₀) (hW₀ : MvPolynomial.constantCoeff W₀≠0)
    (a : σ→₀ℕ) (ha : a∈P.support) : signedSplineDegree w a=0 := by
  have hneg (b : σ→₀ℕ) : signedSplineDegree (fun i => -w i) b = -signedSplineDegree w b := by
    simp only [signedSplineDegree,neg_mul,Finset.sum_neg_distrib]
  have H := signedGrade_nonpositive_of_homogeneous_dvd w W₀ hu P hP hdiv hW₀ a ha
  have H' := signedGrade_nonpositive_of_homogeneous_dvd (fun i => -w i) W₀
    (fun b hb => by rw [hneg,hu b hb,neg_zero]) P hP hdiv hW₀ a ha
  rw [hneg] at H'
  omega

#print axioms signedGrade_zero_of_homogeneous_dvd
end KiwiLean.P3a
