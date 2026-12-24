import GroupedRayRegularity

namespace KiwiLean.P3a
open scoped BigOperators Classical

/-- Two forward binomials with nonparallel directions have no common
nonunit factor, without factoring either polynomial cyclotomically. -/
theorem rayBinomials_relPrime_of_nonparallel {σ : Type*} [Fintype σ]
    (u v : σ→₀ℕ) (hu : u≠0) (hv : v≠0) (i j : σ)
    (h : u i*v j≠u j*v i) :
    IsRelPrime (rayBinomial u) (rayBinomial v) := by
  intro P hPu hPv
  classical
  have hc : MvPolynomial.constantCoeff (rayBinomial u)=1 := by
    simp [rayBinomial,MvPolynomial.constantCoeff_monomial,hu]
  have hunit : IsUnit (MvPolynomial.constantCoeff P) := by
    apply isUnit_of_dvd_one
    rw [←hc]
    exact map_dvd MvPolynomial.constantCoeff hPu
  have hPn : MvPolynomial.constantCoeff P≠0 := IsUnit.ne_zero hunit
  have hS (a : σ→₀ℕ) (ha : a∈P.support) : a=0 := by
    let C := binomial_factor_support_collinear u hu P hPn hPu a ha
    let D := binomial_factor_support_collinear v hv P hPn hPv a ha
    ext k
    by_contra hk
    have H₁ : v j*(u i*a k) = v j*(u k*a i) := congrArg (v j * ·) (C i k)
    have H₂ : v i*(u j*a k) = v i*(u k*a j) := congrArg (v i * ·) (C j k)
    have H₃ : u k*(v i*a j) = u k*(v j*a i) := congrArg (u k * ·) (D i j)
    have H : (u i*v j)*a k = (u j*v i)*a k := by
      calc
        _ = v j*(u i*a k) := by ring
        _ = v j*(u k*a i) := H₁
        _ = u k*(v j*a i) := by ring
        _ = u k*(v i*a j) := H₃.symm
        _ = v i*(u k*a j) := by ring
        _ = v i*(u j*a k) := H₂.symm
        _ = _ := by ring
    exact h (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (by simpa using hk)) H)
  have he : P=MvPolynomial.C (MvPolynomial.constantCoeff P) := by
    ext a
    by_cases ha : a=0
    · subst a
      rw [MvPolynomial.coeff_C]; simp [MvPolynomial.constantCoeff_eq]
    · have hnot : a∉P.support := fun H => ha (hS a H)
      rw [MvPolynomial.notMem_support_iff.mp hnot,MvPolynomial.coeff_C]
      simp [Ne.symm ha]
  rw [he]
  exact hunit.map MvPolynomial.C

#print axioms rayBinomials_relPrime_of_nonparallel
end KiwiLean.P3a
