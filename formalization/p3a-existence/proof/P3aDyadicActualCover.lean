import P3aDyadicOrderCost
import P3aDyadicRadialCover

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators Classical
open KiwiLean.FlagshipP3aOnset

def dyadicWeights (i : ↥dyadicExponents) : ℕ := 2^i.val

theorem dyadicWeights_pos (i : ↥dyadicExponents) : 0<dyadicWeights i := by
  exact pow_pos (by decide) _

/-- For the specified small pure powers of two, every actual normalized
representation has a Boolean excess list whose cost bounds its onset. -/
theorem dyadic_actual_cover {A : Set ℕ} (hA : 0∈A) {N c : ℕ} (hc : 0<c)
    (hval : c.factorization 2≤4) (hcount : ∀ n≥N,repCount dyadicWeights A n=c) :
    ∃ (L : List ℕ) (Q U R : ℤ[X]) (D : Multiset ℕ) (M : ℕ),
      L=profileList M (fun t => D.count (2^(t+1))) ∧ BooleanCover L ∧ L.length=c.factorization 2 ∧
      cost L≤R.natDegree ∧ R.natDegree≤Q.natDegree ∧ Q.natDegree≤N ∧
      Q.eval 1=c ∧
      (1-PowerSeries.X)*(∏ i,PowerSeries.expand (dyadicWeights i) (dyadicWeights_pos i).ne'
        (characteristicSeries A))=(Q:ℤ⟦X⟧) ∧
      Q=(∏ i, U.comp (Polynomial.X^(dyadicWeights i)))*R ∧
      U.coeff 0=1 ∧ (∀ j∈D,1<j) ∧ R=(D.map (fun j => cyclotomic j ℤ)).prod := by
  let : Nonempty ↥dyadicExponents := ⟨⟨0,by decide⟩⟩
  obtain ⟨Q,U,R,_,D,f,hQN,hQ1,hQ,hQR,hU0,hU1,_,_,hD,hR,hcR,hf1,hfb,hfr⟩ :=
    normalized_counts_have_radial_numerator dyadicWeights dyadicWeights_pos A hA N c hc hcount
  let M := D.toFinset.sup id
  have hM (n : ℕ) (hn : n∈D) : n≤M :=
    Finset.le_sup (f := id) (Multiset.mem_toFinset.mpr hn)
  have htail (t : ℕ) (ht : M≤t) : D.count (2^(t+1))=0 := by
    apply Multiset.count_eq_zero_of_notMem
    intro hm
    have H := hM _ hm
    have P := Nat.lt_pow_self (n := t+1) (by decide : 1<(2:ℕ))
    omega
  obtain ⟨G,hG0,hG⟩ := prime_power_integral_recurrence dyadicWeights dyadicWeights_pos D f
    hf1 hfb hfr (b := 2) Nat.prime_two (by rw [Nat.Prime.factorization_self Nat.prime_two]; decide)
    dyadicExponents (by decide) (Equiv.refl _) (by intro i; rfl)
  let m := ∑ t ∈ Finset.range M,D.count (2^(t+1))
  have H := congrArg Int.natAbs hcR
  rw [Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_pow] at H
  have hU : (U.eval 1).natAbs≠0 := Int.natAbs_ne_zero.mpr hU1
  have hR1 : (R.eval 1).natAbs≠0 := by
    intro hz
    rw [hz,mul_zero] at H
    exact hc.ne' H
  have hv : c.factorization 2=3*(U.eval 1).natAbs.factorization 2+m := by
    conv_lhs => rw [H]
    rw [Nat.factorization_mul (pow_ne_zero _ hU) hR1,Finsupp.add_apply,Nat.factorization_pow,
      Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id,
      torsion_numerator_prime_factorization R D hD hR 2 Nat.prime_two,
      ←sum_prime_power_counts D Nat.prime_two hM]
    rw [Fintype.card_coe, show dyadicExponents.card=3 by decide]
  obtain ⟨hb,hm⟩ := dyadic_radial_cover_of_budget D (fun t => G (t+1)) M htail
    (dyadic_mass_of_radial D G hG0 hG) (show m≤4 by omega)
  have hRv : R.natDegree≤Q.natDegree := by
    have hnz : Q≠0 := by intro h; rw [h,Polynomial.eval_zero] at hQ1; exact hc.ne' (by exact_mod_cast hQ1.symm)
    have h := hQR ▸ hnz
    rw [hQR, natDegree_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
    omega
  refine ⟨_,Q,U,R,D,M,rfl,hb,?_,dyadic_cost_le_degree D M R hD hR,hRv,hQN,hQ1,hQ,hQR,hU0,hD,hR⟩
  rw [profileList_length]
  change m=c.factorization 2
  change 2≤m at hm
  omega

#print axioms dyadic_actual_cover
end KiwiLean.P3a
