import LaurentWeightTag

namespace KiwiLean.P3a
open scoped BigOperators
open LaurentPolynomial AddMonoidAlgebra

theorem laurentTag_coeff_zero_ne {σ : Type*} [Fintype σ] (w : σ→ℤ)
    (P : MvPolynomial σ ℤ) (hP : MvPolynomial.constantCoeff P≠0) :
    (laurentTag w P).coeff 0≠0 := by
  intro h
  have H := laurentTag_coeff_coeff w P 0 0
  rw [h] at H
  exact hP (by simpa [signedSplineDegree,MvPolynomial.constantCoeff_eq] using H.symm)

theorem laurent_coeff_at_sum_of_max {R : Type*} [CommRing R]
    (V W : LaurentPolynomial R) (v x : ℤ)
    (hv : v∈V.coeff.support) (hx : x∈W.coeff.support)
    (hV : ∀ i∈V.coeff.support,i≤v) (hW : ∀ i∈W.coeff.support,i≤x) :
    (V*W).coeff (v+x) = V.coeff v * W.coeff x := by
  classical
  simp_rw [AddMonoidAlgebra.coeff_mul,Finsupp.sum]
  rw [Finset.sum_eq_single_of_mem v hv,Finset.sum_eq_single_of_mem x hx,ite_eq_left rfl]
  · intro j hj hjx
    exact ite_eq_right (by omega)
  · intro i hi hiv
    apply Finset.sum_eq_zero
    intro j hj
    have H := hV i hi
    have H' := hW j hj
    exact ite_eq_right (by omega)

theorem signedGrade_nonpositive_of_binomial_dvd {σ : Type*} [Fintype σ]
    (w : σ→ℤ) (u : σ→₀ℕ) (hu : signedSplineDegree w u=0)
    (P : MvPolynomial σ ℤ) (hP : MvPolynomial.constantCoeff P≠0)
    (hdiv : P∣1-MvPolynomial.monomial u 1) (hun : u≠0)
    (a : σ→₀ℕ) (ha : a∈P.support) : signedSplineDegree w a≤0 := by
  classical
  obtain ⟨Q,hQ⟩ := hdiv
  have hQ0 : MvPolynomial.constantCoeff Q≠0 := by
    have H := congrArg MvPolynomial.constantCoeff hQ
    intro h
    rw [map_sub,map_one,map_mul,h,mul_zero,MvPolynomial.constantCoeff_eq,
      MvPolynomial.coeff_monomial,ite_eq_right hun,sub_zero] at H
    exact one_ne_zero H
  let V := laurentTag w P
  let W := laurentTag w Q
  let D : ℤ→WithBot ℤ := fun i => (i : WithBot ℤ)
  have hV0 : V.coeff 0≠0 := laurentTag_coeff_zero_ne w P hP
  have hW0 : W.coeff 0≠0 := laurentTag_coeff_zero_ne w Q hQ0
  have hVn : V≠0 := fun h => hV0 (by rw [h]; simp)
  have hWn : W≠0 := fun h => hW0 (by rw [h]; simp)
  have hvw : V*W=C (1-MvPolynomial.monomial u 1) := by
    change laurentTag w P * laurentTag w Q = _
    rw [←map_mul,←hQ,map_sub (laurentTag w),map_one (laurentTag w),
      laurentTag_monomial,hu,T_zero,mul_one,map_sub C,map_one C]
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

theorem signedGrade_zero_of_binomial_dvd {σ : Type*} [Fintype σ]
    (w : σ→ℤ) (u : σ→₀ℕ) (hu : signedSplineDegree w u=0)
    (P : MvPolynomial σ ℤ) (hP : MvPolynomial.constantCoeff P≠0)
    (hdiv : P∣1-MvPolynomial.monomial u 1) (hun : u≠0)
    (a : σ→₀ℕ) (ha : a∈P.support) : signedSplineDegree w a=0 := by
  have hneg (b : σ→₀ℕ) : signedSplineDegree (fun i => -w i) b = -signedSplineDegree w b := by
    simp only [signedSplineDegree,neg_mul,Finset.sum_neg_distrib]
  have H := signedGrade_nonpositive_of_binomial_dvd w u hu P hP hdiv hun a ha
  have H' := signedGrade_nonpositive_of_binomial_dvd (fun i => -w i) u (by rw [hneg,hu,neg_zero])
    P hP hdiv hun a ha
  rw [hneg] at H'
  omega

#print axioms signedGrade_zero_of_binomial_dvd
end KiwiLean.P3a
