import GroupedRayNumerator
import DirectionProjection
import Mathlib.Algebra.Polynomial.Div

namespace KiwiLean.P3a
open scoped BigOperators Classical

theorem directionProjectionRing_eq_sum {σ : Type*} (u : σ→₀ℕ) (r : σ)
    (P : MvPolynomial σ ℤ) :
    directionProjectionRing u r P =
      ∑ a∈P.support,AddMonoidAlgebra.single (directionProjection u r a) (P.coeff a) := by
  conv_lhs => rw [MvPolynomial.as_sum P]
  simp only [map_sum,directionProjectionRing_monomial]

theorem sum_direction_fiber_zero {σ : Type*} (u : σ→₀ℕ) (r : σ) (P : MvPolynomial σ ℤ)
    (h : directionProjectionRing u r P=0) (z : σ→ℤ) :
    ∑ a∈P.support.filter (fun a => directionProjection u r a=z),P.coeff a = 0 := by
  rw [directionProjectionRing_eq_sum] at h
  have H := congrArg (fun S : AddMonoidAlgebra ℤ (σ→ℤ) => S.coeff z) h
  simp only [AddMonoidAlgebra.coeff_sum,AddMonoidAlgebra.coeff_zero,AddMonoidAlgebra.coeff_single,
    Finsupp.finsetSum_apply] at H
  change (∑ x∈P.support, Finsupp.single (directionProjection u r x) (P.coeff x) z)=0 at H
  rw [←H,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : directionProjection u r x=z <;> simp [hx,Ne.symm]

theorem direction_fiber_first {σ : Type*} [Fintype σ] (u : σ→₀ℕ) (r : σ)
    (hr : 0<u r) (hu : Finset.univ.gcd (fun i => u i)=1)
    (P : MvPolynomial σ ℤ) (z : σ→ℤ)
    (h : (P.support.filter fun a => directionProjection u r a=z).Nonempty) :
    ∃ b∈P.support.filter (fun a => directionProjection u r a=z),
      ∀ a∈P.support.filter (fun a => directionProjection u r a=z),∃ k : ℕ,a=b+k • u := by
  classical
  obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image _ (fun a : σ→₀ℕ => a r) h
  refine ⟨b,hb,?_⟩
  intro a ha
  have he : directionProjection u r a=directionProjection u r b :=
    (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
  rcases (directional_project_eq_iff_primitive_shift u a b r hr hu).mp he with H | ⟨k,hk⟩
  · exact H
  · have H := hmin a ha
    rw [hk] at H
    simp only [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id] at H
    have Hk : k=0 := by
      have h := (Nat.le_mul_of_pos_right k hr)
      omega
    exact ⟨0,by simpa [Hk,eq_comm] using hk⟩

noncomputable def directionSubstitute {σ : Type*} (u : σ→₀ℕ) :
    Polynomial ℤ →+* MvPolynomial σ ℤ :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.monomial u 1)

theorem directionSubstitute_monomial {σ : Type*} (u : σ→₀ℕ) (k : ℕ) (c : ℤ) :
    directionSubstitute u (Polynomial.monomial k c)=MvPolynomial.monomial (k • u) c := by
  change (Polynomial.monomial k c).eval₂ MvPolynomial.C (MvPolynomial.monomial u 1) = _
  rw [Polynomial.eval₂_monomial,rayMonomial_pow]
  rw [MvPolynomial.C_mul_monomial,mul_one]

end KiwiLean.P3a
