import MonomialSliceGrowth
import RationalPrimeTransport

namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators

theorem irreducible_isPrimitive_of_pos_natDegree {R : Type*} [CommRing R] [IsDomain R]
    (P : R[X]) (hP : Irreducible P) (hd : 0<P.natDegree) : P.IsPrimitive := by
  rintro r ⟨Q,hQ⟩
  rcases hP.isUnit_or_isUnit hQ with h | h
  · exact isUnit_C.mp h
  · have H := natDegree_eq_zero_of_isUnit h
    have H' := natDegree_mul (show C r ≠ 0 from fun e => hP.ne_zero (by rw [hQ,e,zero_mul]))
      (IsUnit.ne_zero h)
    rw [hQ,H',natDegree_C,H,add_zero] at hd
    exact (Nat.lt_irrefl _ hd).elim

theorem monomialSlice_eval₂ {σ R K : Type*} [CommRing R] [CommRing K]
    (w : σ→ℕ) (f : R→+*K) (z : K) (P : MvPolynomial σ R) :
    (monomialSlice w P).eval₂ f z = MvPolynomial.eval₂ f (fun i => z^w i) P := by
  change eval₂RingHom f z (MvPolynomial.eval₂ C _ P) = _
  rw [MvPolynomial.hom_eval₂]
  have H : (eval₂RingHom f z).comp (C : R→+*R[X]) = f := by ext x; simp
  rw [H]
  simp

theorem monomialSlice_map {σ R K : Type*} [CommRing R] [CommRing K]
    (w : σ→ℕ) (f : R→+*K) (P : MvPolynomial σ R) :
    (monomialSlice w P).map f = monomialSlice w (MvPolynomial.map f P) := by
  change mapRingHom f (MvPolynomial.eval₂ C _ P) = _
  rw [MvPolynomial.hom_eval₂]
  have H : (mapRingHom f).comp (C : R→+*R[X]) = C.comp f := by ext x; simp
  rw [H,monomialSlice,MvPolynomial.eval₂_map]
  simp

theorem rank_axis_slice_certificate {σ : Type*}
    (P Q : MvPolynomial (Option σ) ℚ) (hi : Irreducible P) (hnd : ¬P∣Q)
    (a : Option σ→₀ℕ) (ha : P.coeff a≠0) (han : 0<a none) :
    ∃ J : MvPolynomial σ ℚ, J≠0 ∧ ∀ (t : σ→ℂ) (z : ℂ),
      MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun o => o.elim z t) P=0 →
      MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun o => o.elim z t) Q=0 →
      MvPolynomial.eval₂ (algebraMap ℚ ℂ) t J=0 := by
  classical
  let e := MvPolynomial.optionEquivLeft ℚ σ
  have hp : Irreducible (e P) := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hi
  have hq : ¬e P∣e Q := fun h => hnd (by simpa using map_dvd e.symm h)
  have hc : (e P).coeff (a none)≠0 := by
    intro hz
    apply ha
    rw [← MvPolynomial.optionEquivLeft_coeff_some_coeff_none ℚ σ a]
    change ((e P).coeff _).coeff _=0
    rw [hz]
    simp
  have hd := han.trans_le (le_natDegree_of_ne_zero hc)
  let K := FractionRing (MvPolynomial σ ℚ)
  obtain ⟨A,B,J,hJ,hbez⟩ := polynomial_clear_primitive_bezout (K:=K) (e P) (e Q)
    (irreducible_isPrimitive_of_pos_natDegree _ hp hd) hp hq
  refine ⟨J,hJ,?_⟩
  intro t z hP hQ
  rw [←eval_rational_axis_slice P] at hP
  rw [←eval_rational_axis_slice Q] at hQ
  let ev := eval₂RingHom (MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) t) z
  have H := congrArg ev hbez
  have hp0 : ev (e P)=0 := by
    simpa [ev,eval_map,specializeRationalSlice,e] using hP
  have hq0 : ev (e Q)=0 := by
    simpa [ev,eval_map,specializeRationalSlice,e] using hQ
  rw [map_add,map_mul,map_mul,hp0,hq0,mul_zero,mul_zero,zero_add] at H
  simpa [ev] using H.symm

#print axioms rank_axis_slice_certificate
end KiwiLean.P3a
