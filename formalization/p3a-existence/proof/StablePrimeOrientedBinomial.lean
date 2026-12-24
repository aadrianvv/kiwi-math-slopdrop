import WeightedBinomialOrientation
import PolydiscDenominatorStability

namespace KiwiLean.P3a
open scoped BigOperators
open MvPolynomial

theorem not_dvd_weighted_monomial {σ : Type*} [Fintype σ]
    (V Q : MvPolynomial σ ℤ) (hc : IsUnit (constantCoeff V)) (hV : ¬IsUnit V)
    (w : σ→ℕ) (hw : ∀ i,0<w i) (n : ℕ) (c : MvPolynomial σ ℤ) (hcn : c≠0)
    (hQ : weightedTag w Q=Polynomial.monomial n c) : ¬V∣Q := by
  classical
  rintro ⟨R,hR⟩
  let P := weightedTag w V
  let T := weightedTag w R
  have H : P*T=Polynomial.monomial n c := by rw [←hQ,hR,map_mul]
  have hpt : P*T≠0 := by
    rw [H]
    exact (Polynomial.monomial_eq_zero_iff c n).not.mpr hcn
  have hp : P≠0 := left_ne_zero_of_mul hpt
  have ht : T≠0 := right_ne_zero_of_mul hpt
  have hconst : P.coeff 0≠0 := by
    intro he
    have Hc := weightedTag_coeff_coeff w V (0 : σ→₀ℕ) 0
    rw [show (weightedTag w V).coeff 0=0 from he] at Hc
    have hh : V.coeff 0=0 := by simpa [splineDegree] using Hc.symm
    exact hc.ne_zero hh
  have htrail : P.natTrailingDegree=0 :=
    (Polynomial.natTrailingDegree_eq_zero).mpr (Or.inr hconst)
  have htop : P.natDegree+T.natDegree=n := by
    rw [←Polynomial.natDegree_mul hp ht,H,Polynomial.natDegree_monomial_eq _ hcn]
  have hbot : T.natTrailingDegree=n := by
    rw [←zero_add T.natTrailingDegree,←htrail,←Polynomial.natTrailingDegree_mul hp ht,H,
      Polynomial.natTrailingDegree_monomial hcn]
  have hdeg : P.natDegree=0 := by
    have HH := T.natTrailingDegree_le_natDegree
    omega
  apply hV
  have HV : V=C (constantCoeff V) := by
    ext a
    by_cases ha : a=0
    · subst a
      rw [coeff_C,ite_eq_left rfl]
      rfl
    · rw [coeff_C,ite_eq_right (Ne.symm ha)]
      have Ha : ∃ i, 0<a i := by
        by_contra! h
        apply ha
        ext i
        exact Nat.eq_zero_of_le_zero (h i)
      obtain ⟨i,hi⟩ := Ha
      have hk : 0<splineDegree w a := (Nat.mul_pos (hw i) hi).trans_le
        (Finset.single_le_sum (f:=fun i => w i*a i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
      have H := weightedTag_coeff_coeff w V a (splineDegree w a)
      rw [ite_eq_left rfl] at H
      have hpz := Polynomial.coeff_eq_zero_of_natDegree_lt (p:=P)
        (show P.natDegree<splineDegree w a from hdeg.symm ▸ hk)
      rw [show (weightedTag w V).coeff _=0 from hpz] at H
      simpa using H.symm
  exact HV.symm ▸ hc.map C

theorem stable_prime_divides_oriented_binomial {σ : Type*} [Fintype σ]
    (V : MvPolynomial σ ℤ) (hp : Prime V)
    (hc : IsUnit (constantCoeff V))
    (hV : ∀ z : σ→ℂ, (∀ i,‖z i‖<1) → eval₂ (algebraMap ℤ ℂ) z V≠0) :
    ∃ a : σ→₀ℕ, a≠0 ∧ V ∣ (1 - monomial a 1) := by
  classical
  obtain ⟨a,b,hab,h⟩ := stable_prime_divides_binomial V hp hc hV
  have hh (a b : σ→₀ℕ) (h : a≤b) (hab : a≠b)
      (hd : V∣(monomial a 1 - monomial b 1)) :
      ∃ s : σ→₀ℕ, s≠0 ∧ V∣1-monomial s 1 := by
    have H : a+(b-a)=b := add_tsub_cancel_of_le h
    have hs : b-a≠0 := fun he => hab (by simpa [he] using H)
    have hmul : (monomial a (1:ℤ) : MvPolynomial σ ℤ) * (1-monomial (b-a) 1) = monomial a 1-monomial b 1 := by
      rw [mul_sub,mul_one,monomial_mul_monomial,one_mul,H]
    rw [←hmul] at hd
    refine ⟨b-a,hs,(hp.dvd_mul.mp hd).resolve_left ?_⟩
    exact not_dvd_weighted_monomial V (monomial a 1) hc hp.not_isUnit (fun _ => 1)
      (fun _ => Nat.one_pos) _ _ (by simp) (weightedTag_monomial _ _ _)
  by_cases h₁ : a≤b
  · exact hh a b h₁ hab h
  by_cases h₂ : b≤a
  · apply hh b a h₂ hab.symm
    rw [←neg_sub]
    exact dvd_neg.mpr h
  obtain ⟨w,hw,he⟩ := equal_positive_weight_for_incomparable a b h₁ h₂
  have H : (monomial a (1:ℤ) : MvPolynomial σ ℤ)-monomial b 1≠0 := by
    intro h
    have H' := congrArg (fun P : MvPolynomial σ ℤ => P.coeff a) (sub_eq_zero.mp h)
    simp [coeff_monomial,hab.symm] at H'
  exact False.elim (not_dvd_weighted_monomial V _ hc hp.not_isUnit w hw _ _ H
    (by rw [map_sub,weightedTag_monomial,weightedTag_monomial,he,←map_sub]) h)

theorem bounded_formal_denominator_prime_divides_binomial {σ : Type*} [Fintype σ]
    (D Q P : MvPolynomial σ ℤ) (F : MvPowerSeries σ ℤ) (M : ℝ)
    (hM : ∀ a, ‖((MvPowerSeries.coeff a F:ℤ):ℂ)‖≤M)
    (h : (D : MvPowerSeries σ ℤ)*F=Q)
    (hp : Prime P) (hd : P∣D) (hn : ¬P∣Q) :
    ∃ a : σ→₀ℕ, a≠0 ∧ P∣1-monomial a 1 :=
  stable_prime_divides_oriented_binomial P hp
    (reduced_formal_denominator_prime_constant_unit D Q P F h hp hd hn)
    (bounded_formal_denominator_prime_zero_free D Q P F M hM h hp hd hn)

#print axioms bounded_formal_denominator_prime_divides_binomial
end KiwiLean.P3a
