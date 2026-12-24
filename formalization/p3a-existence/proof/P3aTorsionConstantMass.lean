import TorsionPolynomial
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 1300000

/-- At one, the normalized ordered-count numerator splits into the degree-zero
nontorsion part (repeated once per weight) and the cyclotomic factor product. -/
theorem normalized_counts_constant_cyclotomic_mass {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι→ℕ) (hw : ∀ i,0<w i) (A : Set ℕ) (hA : 0∈A)
    (N c : ℕ) (hc : 0<c) (hcount : ∀ n≥N,repCount w A n=c) :
    ∃ (U R : ℤ[X]) (B : ℤ⟦X⟧) (D : Multiset ℕ),
      U.coeff 0=1 ∧ U.eval 1≠0 ∧ PowerSeries.constantCoeff B=1 ∧
      characteristicSeries A=(U:ℤ⟦X⟧)*B ∧
      (1-PowerSeries.X)*(∏ i, PowerSeries.expand (w i) (hw i).ne' B)=(R:ℤ⟦X⟧) ∧
      (∀ j∈D,1<j) ∧ R=(D.map (fun j => cyclotomic j ℤ)).prod ∧
      (c:ℤ)=((U.eval 1)^(Fintype.card ι))*(R.eval 1) := by
  obtain ⟨U,R,H,B,hU0,hR0,hR1,_,hB,hAB,hR,hT,_,hUnt⟩ :=
    normalized_counts_cyclotomic_reduction w hw A hA N c hc hcount
  obtain ⟨D,hD,hRD⟩ := torsion_polynomial_eq_cyclotomic_product R hR0 hR1 hT
  obtain ⟨Q,hQ1,hQ⟩ := exact_weighted_product_of_eventual_constancy hw A N c hcount
  let V : ℤ[X] := ∏ i, U.comp (Polynomial.X^(w i))
  have HE : Q=V*R := by
    apply Polynomial.coe_injective
    have H := hQ
    rw [hAB] at H
    simp_rw [map_mul] at H
    rw [Finset.prod_mul_distrib] at H
    have hV : (∏ i, PowerSeries.expand (w i) (hw i).ne' (U:ℤ⟦X⟧))=(V:ℤ⟦X⟧) := by
      change _=(Polynomial.coeToPowerSeries.ringHom (R:=ℤ)) (∏ i,U.comp (Polynomial.X^(w i)))
      rw [map_prod]
      exact Finset.prod_congr rfl fun i _ => poly_coe_expand U (hw i).ne'
    rw [Polynomial.coe_mul]
    rw [hV] at H
    calc (Q:ℤ⟦X⟧) = (1-PowerSeries.X)*((V:ℤ⟦X⟧)*(∏ i, PowerSeries.expand (w i) (hw i).ne' B)) := H.symm
         _ = _ := by rw [←hR];ring
  have H := congrArg (fun P : ℤ[X] => P.eval 1) HE
  rw [hQ1,Polynomial.eval_mul,show V.eval 1 = (U.eval 1)^Fintype.card ι from by
    unfold V
    simp [Polynomial.eval_prod,Polynomial.eval_comp]] at H
  refine ⟨U,R,B,D,hU0,?_,hB,hAB,hR,hD,hRD,H⟩
  intro hz
  rw [hz,zero_pow Fintype.card_ne_zero,zero_mul] at H
  exact hc.ne' (by exact_mod_cast H)

theorem cyclotomic_eval_one_nat_factorization {p n : ℕ} (hp : p.Prime) (hn : 1<n) :
    ((Polynomial.eval 1 (cyclotomic n ℤ)).natAbs).factorization p =
      if ∃ j : ℕ, n=p^(j+1) then 1 else 0 := by
  classical
  by_cases h : ∃ q : ℕ, q.Prime ∧ ∃ j : ℕ, n=q^(j+1)
  · obtain ⟨q,hq,j,rfl⟩ := h
    let _ : Fact q.Prime := ⟨hq⟩
    rw [eval_one_cyclotomic_prime_pow j,Int.natAbs_natCast]
    by_cases hqp : q=p
    · subst q
      rw [hp.factorization_self,ite_eq_left ⟨j,rfl⟩]
    · have hnot : ¬∃ k : ℕ, q^(j+1)=p^(k+1) := by
        rintro ⟨k,hk⟩
        have h := congrArg (fun v : ℕ => v.factorization p) hk
        rw [hq.factorization_pow,hp.factorization_pow,Finsupp.single_eq_of_ne (Ne.symm hqp),
          Finsupp.single_eq_same] at h
        omega
      rw [hq.factorization,Finsupp.single_eq_of_ne (Ne.symm hqp),ite_eq_right hnot]
  · have hN {q : ℕ} (hq : q.Prime) (j : ℕ) : q^j≠n := by
      rcases j with rfl | j
      · simpa only [pow_zero,ne_eq] using (Ne.symm hn.ne')
      · exact fun he => h ⟨q,hq,j,he.symm⟩
    have hnot : ¬∃ j : ℕ, n=p^(j+1) := fun hP =>
      h ⟨p,hp,hP⟩
    rw [eval_one_cyclotomic_not_prime_pow hN,Int.natAbs_one,Nat.factorization_one,Finsupp.zero_apply,
      ite_eq_right hnot]

#print axioms normalized_counts_constant_cyclotomic_mass
#print axioms cyclotomic_eval_one_nat_factorization
end KiwiLean.P3a
