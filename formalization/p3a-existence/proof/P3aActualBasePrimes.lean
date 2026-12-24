import BasePrimeExcess
import WeightedCoverSupport

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators Classical

/-- The actual eventual count satisfies the prescribed covering-excess
sumset at every prime of a common base. -/
theorem normalized_counts_base_prime_necessity {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (A : Set ℕ) (hA : 0 ∈ A)
    (N c : ℕ) (hc : 0 < c) (hcount : ∀ n ≥ N, repCount w A n = c)
    {b : ℕ} (hb : 1 < b) (B : Finset ℕ) (hz : 0 ∈ B)
    {k : ℕ} (hk : k ∈ B) (hk0 : k ≠ 0) (e : ι ≃ B)
    (he : ∀ i, w i = b ^ (e i).val) :
    ∀ p : ℕ, p.Prime → p ∣ b →
      FoldSumset (IsCoverExcess B) (b.factorization p) (c.factorization p) := by
  obtain ⟨U,R,_,D,f,_,hU1,_,_,hD,hRD,hcR,hf1,hf,hr⟩ :=
    normalized_counts_have_joint_torsion_radial_data w hw A hA N c hc hcount
  intro p hp hpb
  have ha : 0 < b.factorization p := by
    have H := hp.mem_primeFactors hpb (by omega : b ≠ 0)
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp H)
  obtain ⟨G,hG0,hG⟩ := prime_power_integral_recurrence w hw D f hf1 hf hr hp ha B hz e he
  let a := b.factorization p
  let g (r : Fin a) (t : ℕ) := G (r.val+1+a*t)
  have hg (r : Fin a) (t : ℕ) :
      coverMass B (g r) t = 1 + D.count (p^(r.val+1+a*t)) := by
    exact prime_power_residue_cover B D G hG0 hG (r.val+1) (by omega) r.isLt t
  have H := congrArg Int.natAbs hcR
  rw [Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_pow] at H
  have hU : (U.eval 1).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hU1
  have hR1 : (R.eval 1).natAbs ≠ 0 := by
    intro hx
    rw [hx,mul_zero] at H
    exact hc.ne' H
  have hcard : Fintype.card ι = B.card := (Fintype.card_congr e).trans (Fintype.card_coe B)
  have hmass := congrArg (fun c : ℕ => c.factorization p) H
  rw [Nat.factorization_mul (pow_ne_zero _ hU) hR1,Finsupp.add_apply,Nat.factorization_pow,
    Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id,torsion_numerator_prime_factorization R D hD hRD p hp,
    hcard] at hmass
  rw [hmass]
  exact base_prime_fold_of_residue_covers ha hp B hz hk hk0 D ((U.eval 1).natAbs.factorization p) g hg

#print axioms normalized_counts_base_prime_necessity
end KiwiLean.P3a
