import BinomialFactorGrade

namespace KiwiLean.P3a
open scoped BigOperators

theorem binomial_factor_support_collinear {σ : Type*} [Fintype σ]
    (u : σ→₀ℕ) (hu : u≠0) (P : MvPolynomial σ ℤ)
    (hP : MvPolynomial.constantCoeff P≠0) (hdiv : P∣1-MvPolynomial.monomial u 1)
    (a : σ→₀ℕ) (ha : a∈P.support) (i j : σ) :
    u i * a j = u j * a i := by
  classical
  let w (k : σ) : ℤ := (if k=j then (u i:ℤ) else 0) - (if k=i then (u j:ℤ) else 0)
  have he (v : σ→₀ℕ) : signedSplineDegree w v = (u i:ℤ)*v j-(u j:ℤ)*v i := by
    unfold signedSplineDegree w
    simp_rw [sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have H := signedGrade_zero_of_binomial_dvd w u (by rw [he,mul_comm (u i:ℤ),sub_self])
    P hP hdiv hu a ha
  rw [he,sub_eq_zero] at H
  exact_mod_cast H

theorem ray_primitive_divides_coordinate {σ : Type*} [Fintype σ]
    (u a : σ→₀ℕ) (hPrimitive : Finset.univ.gcd (fun i => u i)=1)
    (h : ∀ i j,u i*a j=u j*a i) (i : σ) :
    u i∣a i := by
  have H : u i ∣ Finset.univ.gcd (fun j => u j*a i) := by
    apply Finset.dvd_gcd
    intro j _
    rw [←h i j]
    exact dvd_mul_right _ _
  rwa [Finset.gcd_mul_right, hPrimitive,one_mul,normalize_eq] at H

theorem ray_primitive_multiple {σ : Type*} [Fintype σ]
    (u a : σ→₀ℕ) (hu : u≠0) (hPrimitive : Finset.univ.gcd (fun i => u i)=1)
    (h : ∀ i j,u i*a j=u j*a i) :
    ∃ k : ℕ, a=k • u := by
  classical
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hu
  have hp := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  obtain ⟨k,hk⟩ := ray_primitive_divides_coordinate u a hPrimitive h i
  refine ⟨k,?_⟩
  ext j
  have H := h i j
  rw [hk] at H
  simp only [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id]
  apply Nat.eq_of_mul_eq_mul_left hp
  simpa only [mul_assoc,mul_left_comm,mul_comm] using H

#print axioms binomial_factor_support_collinear
#print axioms ray_primitive_multiple
end KiwiLean.P3a
