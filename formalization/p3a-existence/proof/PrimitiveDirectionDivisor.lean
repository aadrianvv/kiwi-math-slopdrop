import GroupedRayRegularity

namespace KiwiLean.P3a
open scoped BigOperators Classical

theorem primitive_direction_binomial_divisor_support {σ : Type*} [Fintype σ]
    (u : σ→₀ℕ) (hu : u≠0) (hgu : Finset.univ.gcd (fun i => u i)=1)
    (m : ℕ) (hm : 0<m) (D : MvPolynomial σ ℤ) (hD : D∣rayBinomial (m • u)) :
    ∀ a∈D.support,∃ k : ℕ,a=k • u := by
  classical
  have hn : m • u≠0 := by
    obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hu
    intro hz
    have H := DFunLike.congr_fun hz i
    exact (Nat.mul_ne_zero hm.ne' (Finsupp.mem_support_iff.mp hi)) (by
      simpa [Finsupp.smul_apply] using H)
  have hc : MvPolynomial.constantCoeff (rayBinomial (m • u))=1 := by
    simp [rayBinomial,MvPolynomial.constantCoeff_monomial,hu,hm.ne']
  have hunit : IsUnit (MvPolynomial.constantCoeff D) := by
    apply isUnit_of_dvd_one
    rw [←hc]
    exact map_dvd MvPolynomial.constantCoeff hD
  intro a ha
  apply ray_primitive_multiple u a hu hgu
  intro i j
  have hs := binomial_factor_support_collinear (m • u) hn D hunit.ne_zero hD a ha i j
  simp only [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id,mul_assoc] at hs
  exact Nat.eq_of_mul_eq_mul_left hm hs

theorem directional_support_reify {σ : Type*} (u : σ→₀ℕ)
    (D : MvPolynomial σ ℤ) (h : ∀ a∈D.support,∃ k : ℕ,a=k • u) :
    ∃ Q : Polynomial ℤ, D=directionSubstitute u Q := by
  classical
  choose k hk using fun a : D.support => h a.1 a.2
  refine ⟨∑ a∈D.support.attach,Polynomial.monomial (k a) (D.coeff a.1),?_⟩
  rw [map_sum]
  conv_lhs => rw [MvPolynomial.as_sum D,←Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro a ha
  rw [directionSubstitute_monomial,←hk a]

theorem primitive_direction_binomial_divisor_reify {σ : Type*} [Fintype σ]
    (u : σ→₀ℕ) (hu : u≠0) (hgu : Finset.univ.gcd (fun i => u i)=1)
    (m : ℕ) (hm : 0<m) (D : MvPolynomial σ ℤ) (hD : D∣rayBinomial (m • u)) :
    ∃ Q : Polynomial ℤ, D=directionSubstitute u Q :=
  directional_support_reify u D (primitive_direction_binomial_divisor_support u hu hgu m hm D hD)

#print axioms primitive_direction_binomial_divisor_reify
end KiwiLean.P3a
