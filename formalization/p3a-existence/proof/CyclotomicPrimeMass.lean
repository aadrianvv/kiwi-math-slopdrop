import P3aTorsionConstantMass

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 1300000

theorem cyclotomic_eval_one_nonzero_int {n : ℕ} (hn : 1<n) :
    Polynomial.eval 1 (cyclotomic n ℤ)≠0 := by
  by_cases h : ∃ q : ℕ, q.Prime ∧ ∃ j : ℕ,n=q^(j+1)
  · obtain ⟨q,hq,j,rfl⟩ := h
    let _ : Fact q.Prime := ⟨hq⟩
    rw [eval_one_cyclotomic_prime_pow j]
    exact_mod_cast hq.ne_zero
  · have H {q : ℕ} (hq : q.Prime) (j : ℕ) : q^j≠n := by
      rcases j with rfl | j
      · simpa only [pow_zero] using (Ne.symm hn.ne')
      · exact fun he => h ⟨q,hq,j,he.symm⟩
    rw [eval_one_cyclotomic_not_prime_pow H]
    exact one_ne_zero

theorem torsion_numerator_prime_factorization (R : ℤ[X]) (D : Multiset ℕ)
    (hD : ∀ n∈D,1<n) (hR : R=(D.map (fun j => cyclotomic j ℤ)).prod)
    (p : ℕ) (hp : p.Prime) :
    (R.eval 1).natAbs.factorization p =
      (D.map (fun n => if ∃ j : ℕ,n=p^(j+1) then 1 else 0)).sum := by
  classical
  rw [hR]
  clear hR R
  induction D using Multiset.induction_on with
  | empty => simp
  | cons n D ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,Polynomial.eval_mul,Int.natAbs_mul]
    have hn' := hD n (Multiset.mem_cons_self _ _)
    have hne : (eval 1 (cyclotomic n ℤ)).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (cyclotomic_eval_one_nonzero_int hn')
    have hnde : (eval 1 (D.map (fun j => cyclotomic j ℤ)).prod).natAbs ≠ 0 := by
      apply Int.natAbs_ne_zero.mpr
      rw [eval_multiset_prod,Multiset.map_map]
      apply Multiset.prod_ne_zero
      intro hz
      obtain ⟨t,ht,he⟩ := Multiset.mem_map.mp hz
      exact cyclotomic_eval_one_nonzero_int (hD t (Multiset.mem_cons_of_mem ht)) he
    rw [Nat.factorization_mul hne hnde,Finsupp.add_apply,
      cyclotomic_eval_one_nat_factorization hp hn',
      ih (fun n hn => hD n (Multiset.mem_cons_of_mem hn)),Multiset.map_cons,Multiset.sum_cons]

/-- Every prime exponent of the eventual constant splits into the repeated
nontorsion mass and the number of that prime's cyclotomic power factors. -/
theorem eventual_constant_factorization_from_torsion {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι→ℕ) (hw : ∀ i,0<w i) (A : Set ℕ) (hA : 0∈A)
    (N c : ℕ) (hc : 0<c) (hcount : ∀ n≥N,repCount w A n=c) :
    ∃ (U R : ℤ[X]) (B : ℤ⟦X⟧) (D : Multiset ℕ),
      U.coeff 0=1 ∧ PowerSeries.constantCoeff B=1 ∧
      characteristicSeries A=(U:ℤ⟦X⟧)*B ∧
      (1-PowerSeries.X)*(∏ i, PowerSeries.expand (w i) (hw i).ne' B)=(R:ℤ⟦X⟧) ∧
      (∀ j∈D,1<j) ∧ R=(D.map (fun j => cyclotomic j ℤ)).prod ∧
      ∀ p : ℕ, p.Prime → c.factorization p =
        Fintype.card ι * (U.eval 1).natAbs.factorization p +
        (D.map (fun n => if ∃ j : ℕ,n=p^(j+1) then 1 else 0)).sum := by
  obtain ⟨U,R,B,D,hU0,hU1,hB,hAB,hR,hD,hRD,hcR⟩ :=
    normalized_counts_constant_cyclotomic_mass w hw A hA N c hc hcount
  refine ⟨U,R,B,D,hU0,hB,hAB,hR,hD,hRD,fun p hp => ?_⟩
  have H := congrArg Int.natAbs hcR
  rw [Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_pow] at H
  have hU : (U.eval 1).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hU1
  have hR1 : (R.eval 1).natAbs ≠ 0 := by
    intro he
    rw [he,mul_zero] at H
    exact hc.ne' H
  conv_lhs => rw [H]
  rw [Nat.factorization_mul (pow_ne_zero _ hU) hR1,Finsupp.add_apply,
    Nat.factorization_pow,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id,
    torsion_numerator_prime_factorization R D hD hRD p hp]

#print axioms eventual_constant_factorization_from_torsion
end KiwiLean.P3a
