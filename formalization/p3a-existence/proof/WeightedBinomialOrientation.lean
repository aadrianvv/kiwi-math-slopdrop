import StablePrimeBinomial

namespace KiwiLean.P3a
open scoped BigOperators

theorem equal_positive_weight_for_incomparable {σ : Type*} [Fintype σ]
    (a b : σ→₀ℕ) (hab : ¬ a≤b) (hba : ¬ b≤a) :
    ∃ w : σ→ℕ, (∀ i,0<w i) ∧ splineDegree w a=splineDegree w b := by
  classical
  let A := ∑ i,(a i-b i)
  let B := ∑ i,(b i-a i)
  have ha : ∃ i,b i<a i := by
    by_contra! h
    exact hab (Finsupp.le_def.mpr h)
  have hb : ∃ i,a i<b i := by
    by_contra! h
    exact hba (Finsupp.le_def.mpr h)
  have hA : 0<A := by
    obtain ⟨i,hi⟩ := ha
    exact (Nat.sub_pos_of_lt hi).trans_le
      (Finset.single_le_sum (f:=fun i => a i-b i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  have hB : 0<B := by
    obtain ⟨i,hi⟩ := hb
    exact (Nat.sub_pos_of_lt hi).trans_le
      (Finset.single_le_sum (f:=fun i => b i-a i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  let w i := if b i<a i then B else A
  refine ⟨w,fun i => by dsimp [w]; split <;> assumption,?_⟩
  have H (i : σ) : w i*a i + A*(b i-a i) = w i*b i+B*(a i-b i) := by
    dsimp [w]
    split <;> rename_i hh
    · rw [Nat.sub_eq_zero_of_le hh.le,mul_zero,add_zero,←Nat.mul_add,
        Nat.add_sub_of_le hh.le]
    · have h := le_of_not_gt hh
      rw [Nat.sub_eq_zero_of_le h,mul_zero,add_zero,←Nat.mul_add,Nat.add_sub_of_le h]
  have H' := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => H i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at H'
  change splineDegree w a + A*B = splineDegree w b + B*A at H'
  rw [mul_comm B A] at H'
  exact Nat.add_right_cancel H'

noncomputable def weightedTag {σ : Type*} (w : σ→ℕ) :
    MvPolynomial σ ℤ →+* Polynomial (MvPolynomial σ ℤ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X^w i)

theorem weightedTag_monomial {σ : Type*} [Fintype σ] (w : σ→ℕ)
    (a : σ→₀ℕ) (c : ℤ) :
    weightedTag w (MvPolynomial.monomial a c) =
      Polynomial.monomial (splineDegree w a) (MvPolynomial.monomial a c) := by
  classical
  change MvPolynomial.eval₂ _ _ _ = _
  rw [MvPolynomial.eval₂_monomial,Finsupp.prod_of_support_subset (s:=Finset.univ)
    a (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  simp only [RingHom.comp_apply,mul_pow,←map_pow,←pow_mul,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,←map_prod,splineDegree, mul_comm (w _)]
  rw [←mul_assoc,←map_mul,Polynomial.C_mul_X_pow_eq_monomial]
  congr 1
  rw [MvPolynomial.monomial_eq]
  rw [Finsupp.prod_of_support_subset (s:=Finset.univ) a (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]

theorem weightedTag_coeff_coeff {σ : Type*} [Fintype σ] (w : σ→ℕ)
    (P : MvPolynomial σ ℤ) (a : σ→₀ℕ) (k : ℕ) :
    ((weightedTag w P).coeff k).coeff a = if splineDegree w a=k then P.coeff a else 0 := by
  classical
  conv_lhs => rw [P.as_sum,map_sum,Polynomial.finsetSum_coeff]
  rw [MvPolynomial.coeff_sum]
  by_cases ha : a∈P.support
  · rw [Finset.sum_eq_single_of_mem a ha]
    · rw [weightedTag_monomial,Polynomial.coeff_monomial]
      split <;> simp [MvPolynomial.coeff_monomial]
    · intro b _ hba
      rw [weightedTag_monomial,Polynomial.coeff_monomial]
      split <;> simp [MvPolynomial.coeff_monomial,hba]
  · have h : P.coeff a=0 := by
      by_contra hn
      exact ha (MvPolynomial.mem_support_iff.mpr hn)
    rw [h,ite_self]
    apply Finset.sum_eq_zero
    intro b hb
    have hba : b≠a := fun he => ha (he ▸ hb)
    rw [weightedTag_monomial,Polynomial.coeff_monomial]
    split <;> simp [MvPolynomial.coeff_monomial,hba]

#print axioms equal_positive_weight_for_incomparable
#print axioms weightedTag_coeff_coeff
end KiwiLean.P3a
