import DirectionProjectionCancellation

namespace KiwiLean.P3a
open MvPowerSeries
open scoped BigOperators Classical

noncomputable def rayGeometricPoly {σ : Type*} (u : σ→₀ℕ) (n : ℕ) : MvPolynomial σ ℤ :=
  ∑ j∈Finset.range n,(MvPolynomial.monomial u 1)^j

theorem rayGeometricPoly_eval_one {σ : Type*} (u : σ→₀ℕ) (n : ℕ) :
    MvPolynomial.eval (fun _ => (1:ℤ)) (rayGeometricPoly u n) = n := by
  simp [rayGeometricPoly,MvPolynomial.eval_monomial,Finsupp.prod]

theorem rayBinomial_factor_geometric {σ : Type*} (u : σ→₀ℕ) (n : ℕ) :
    rayBinomial (n • u) = rayGeometricPoly u n*rayBinomial u := by
  rw [rayBinomial,←rayMonomial_pow]
  exact (geom_sum_mul_neg (MvPolynomial.monomial u 1) n).symm

theorem projected_group_regular_at_one {σ ι : Type*} [Fintype σ] [DecidableEq ι]
    (I : Finset ι) (i : ι) (hi : i∈I) (u : ι→σ→₀ℕ) (r : σ)
    (hr : 0<u i r) (hu : Finset.univ.gcd (fun x => u i x)=1)
    (m : ℕ) (W P : MvPolynomial σ ℤ) (N : ι→MvPolynomial σ ℤ)
    (D : ι→MvPolynomial σ ℤ)
    (hDi : D i=rayBinomial (m • u i))
    (hW : directionProjectionRing (u i) r W≠0)
    (hD : ∀ j∈I,j≠i → directionProjectionRing (u i) r (D j)≠0)
    (he : W*(∑ j∈I,N j*(∏ k∈I.erase j,D k))=P*(∏ k∈I,D k)) :
    ∃ Q : MvPolynomial σ ℤ,
      N i=rayBinomial (u i)*Q ∧ D i=rayBinomial (u i)*rayGeometricPoly (u i) m ∧
      MvPolynomial.eval (fun _ => (1:ℤ)) (rayGeometricPoly (u i) m)=(m:ℤ) := by
  have hzero : directionProjectionRing (u i) r (D i)=0 := by
    rw [hDi,rayBinomial,directionProjectionRing_kills_binomial_iff]
    funext j
    simp only [directionProjection_apply,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_mul,Nat.cast_id,
      Pi.zero_apply]
    ring
  have H := directional_numerator_vanishes I i hi (directionProjectionRing (u i) r)
    W P N D hW hzero hD he
  obtain ⟨Q,hQ⟩ := directional_projection_cancels_binomial (u i) r hr hu (N i) H
  exact ⟨Q,hQ,by rw [hDi,rayBinomial_factor_geometric,mul_comm],rayGeometricPoly_eval_one _ _⟩

#print axioms projected_group_regular_at_one
end KiwiLean.P3a
