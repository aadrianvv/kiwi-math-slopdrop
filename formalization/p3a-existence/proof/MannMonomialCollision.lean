import MannRootsOfUnity
open scoped BigOperators
namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators

def splineDegree {σ : Type*} [Fintype σ] (w : σ→ℕ) (u : σ→₀ℕ) : ℕ := ∑ i,w i*u i

noncomputable def monomialSlice {σ K : Type*} [CommRing K] (w : σ→ℕ)
    (V : MvPolynomial σ K) : K[X] :=
  MvPolynomial.eval₂ Polynomial.C (fun i => X ^ w i) V

theorem monomialSlice_monomial {σ K : Type*} [Fintype σ] [CommRing K]
    (w : σ→ℕ) (u : σ→₀ℕ) (c : K) :
    monomialSlice w (MvPolynomial.monomial u c) = monomial (splineDegree w u) c := by
  classical
  rw [monomialSlice,MvPolynomial.eval₂_monomial,Finsupp.prod_of_support_subset (s:=Finset.univ)
    u (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  simp_rw [←pow_mul,Finset.prod_pow_eq_pow_sum,splineDegree]
  rw [C_mul_X_pow_eq_monomial]

theorem monomialSlice_as_sum {σ K : Type*} [Fintype σ] [CommRing K]
    (w : σ→ℕ) (V : MvPolynomial σ K) :
    monomialSlice w V = ∑ u∈V.support,monomial (splineDegree w u) (V.coeff u) := by
  classical
  let f := MvPolynomial.eval₂Hom (R:=K) Polynomial.C (fun i => X ^ w i)
  have H := congrArg f V.as_sum
  rw [map_sum] at H
  change monomialSlice w V = ∑ u∈V.support,monomialSlice w (MvPolynomial.monomial u (V.coeff u)) at H
  simpa only [monomialSlice_monomial] using H

noncomputable def mannBinomial {σ K : Type*} [CommRing K] (m : ℕ) (u v : σ→₀ℕ) :
    MvPolynomial σ K := MvPolynomial.monomial (m • u) 1 - MvPolynomial.monomial (m • v) 1

theorem mannBinomial_eval_at_slice {σ K L : Type*} [Fintype σ] [CommRing K] [Field L]
    (w : σ→ℕ) (f : K→+*L) (z : L) (m : ℕ) (u v : σ→₀ℕ) :
    (monomialSlice w (mannBinomial m u v : MvPolynomial σ K)).eval₂ f z =
      (z^splineDegree w u)^m-(z^splineDegree w v)^m := by
  have H (a : σ→₀ℕ) : splineDegree w (m • a)=splineDegree w a*m := by
    simp only [splineDegree,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change (MvPolynomial.eval₂Hom Polynomial.C (fun i => X^w i) (mannBinomial m u v)).eval₂ f z = _
  rw [mannBinomial,map_sub,eval₂_sub]
  change ((monomialSlice w (MvPolynomial.monomial (m • u) 1)).eval₂ f z) -
    ((monomialSlice w (MvPolynomial.monomial (m • v) 1)).eval₂ f z) = _
  rw [monomialSlice_monomial,monomialSlice_monomial,eval₂_monomial,eval₂_monomial,map_one,one_mul,one_mul,
    H,H,pow_mul,pow_mul]

/-- Every root of a stable integral monomial specialization lies on one
of the finitely many fixed Mann binomials from the target support. -/
theorem stable_monomial_slice_root_has_mann_binomial {σ : Type*} [Fintype σ]
    (V : MvPolynomial σ ℤ) (hc : IsUnit (MvPolynomial.constantCoeff V))
    (hV : ∀ z : σ→ℂ, (∀ i,‖z i‖<1) → MvPolynomial.eval₂ (algebraMap ℤ ℂ) z V≠0)
    (w : σ→ℕ) (hw : ∀ i,0<w i) (z : ℂ)
    (hz : z∈((monomialSlice w V).map (algebraMap ℤ ℂ)).roots) :
    ∃ a∈V.support,∃ b∈V.support,a≠b ∧
      (monomialSlice w (mannBinomial (mannExponent V.support.card) a b : MvPolynomial σ ℤ)).eval₂
        (algebraMap ℤ ℂ) z=0 := by
  classical
  have ht := polydisc_stable_integer_specializations_torsion V hc hV w hw z hz
  obtain ⟨m,hm,hzm⟩ := ht
  have hP : ((monomialSlice w V).map (algebraMap ℤ ℂ))≠0 := by
    intro he
    rw [he,roots_zero] at hz
    exact Multiset.notMem_zero z hz
  have H := (mem_roots hP).mp hz
  change ((monomialSlice w V).map (algebraMap ℤ ℂ)).eval z=0 at H
  rw [eval_map,monomialSlice_as_sum,eval₂_finsetSum] at H
  simp only [eval₂_monomial] at H
  have hS : V.support.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    exact hP (by rw [MvPolynomial.support_eq_empty.mp he]; simp [monomialSlice])
  obtain ⟨a,ha,b,hb,hab,he⟩ := mann_relation_has_bounded_collision V.support hS
    (fun a => (V.coeff a:ℚ))
    (fun a ha => by exact_mod_cast MvPolynomial.mem_support_iff.mp ha)
    (splineDegree w) z m hm hzm (by exact_mod_cast H)
  refine ⟨a,ha,b,hb,hab,?_⟩
  rw [mannBinomial_eval_at_slice,he,sub_self]

#print axioms stable_monomial_slice_root_has_mann_binomial
end KiwiLean.P3a
