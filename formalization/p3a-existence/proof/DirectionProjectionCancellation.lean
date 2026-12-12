import DirectionProjectionFiber

namespace KiwiLean.P3a
open scoped BigOperators Classical

theorem directionFiber_has_regular_numerator {σ : Type*} [Fintype σ]
    (u : σ→₀ℕ) (r : σ) (hr : 0<u r) (hu : Finset.univ.gcd (fun i => u i)=1)
    (N : MvPolynomial σ ℤ) (hN : directionProjectionRing u r N=0)
    (z : σ→ℤ) (hz : z∈N.support.image (directionProjection u r)) :
    ∃ b : σ→₀ℕ, ∃ Q : Polynomial ℤ, Q.eval 1=0 ∧
      (∑ a∈N.support.filter (fun a => directionProjection u r a=z),MvPolynomial.monomial a (N.coeff a)) =
        MvPolynomial.monomial b 1 * directionSubstitute u Q := by
  classical
  let S := N.support.filter (fun a => directionProjection u r a=z)
  have hS : S.Nonempty := by
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hz
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,he⟩⟩
  obtain ⟨b,hb,hb'⟩ := direction_fiber_first u r hr hu N z hS
  have H (a : S) : ∃ k : ℕ,a.1=b+k • u := hb' a.1 a.2
  choose k hk using H
  refine ⟨b,∑ a∈S.attach,Polynomial.monomial (k a) (N.coeff a.1),?_,?_⟩
  · rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_monomial,one_pow,mul_one,Finset.sum_attach]
    convert sum_direction_fiber_zero u r N hN z using 1
    exact Finset.sum_congr (Finset.ext (fun a => by simp [S])) (fun _ _ => rfl)
  · rw [map_sum,Finset.mul_sum]
    rw [←Finset.sum_attach S (fun a => MvPolynomial.monomial a (N.coeff a))]
    apply Finset.sum_congr rfl
    intro a _
    rw [directionSubstitute_monomial,MvPolynomial.monomial_mul_monomial,one_mul,←hk a]

theorem directional_projection_cancels_binomial {σ : Type*} [Fintype σ]
    (u : σ→₀ℕ) (r : σ) (hr : 0<u r) (hu : Finset.univ.gcd (fun i => u i)=1)
    (N : MvPolynomial σ ℤ) (hN : directionProjectionRing u r N=0) :
    rayBinomial u∣N := by
  classical
  let f := directionProjection u r
  let I := N.support.image f
  have hsum : (∑ z∈I,∑ a∈N.support.filter (fun a => f a=z),MvPolynomial.monomial a (N.coeff a))=N := by
    rw [Finset.sum_fiberwise_eq_sum_filter]
    have hFilter : (N.support.filter (fun a => f a∈I))=N.support := by
      exact Finset.filter_eq_self.mpr (fun a ha => Finset.mem_image_of_mem f ha)
    rw [hFilter,MvPolynomial.support_sum_monomial_coeff]
  rw [←hsum]
  apply Finset.dvd_sum
  intro z hz
  obtain ⟨b,Q,hQ,hEq⟩ := directionFiber_has_regular_numerator u r hr hu N hN z hz
  have hroot : Polynomial.X-Polynomial.C (1:ℤ)∣Q := Polynomial.dvd_iff_isRoot.mpr hQ
  have hh : (1-Polynomial.X)∣Q := by
    obtain ⟨T,hT⟩ := hroot
    exact ⟨-T,by rw [hT,Polynomial.C_1]; ring⟩
  have hm := map_dvd (directionSubstitute u) hh
  have hmono : directionSubstitute u Polynomial.X=MvPolynomial.monomial u 1 := by
    simp [directionSubstitute,Polynomial.eval₂RingHom]
  rw [map_sub,map_one,hmono] at hm
  rw [hEq,rayBinomial]
  exact dvd_mul_of_dvd_right hm _

#print axioms directional_projection_cancels_binomial
end KiwiLean.P3a
