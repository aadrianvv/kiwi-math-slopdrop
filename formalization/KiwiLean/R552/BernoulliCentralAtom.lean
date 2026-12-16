import KiwiLean.R552.BernoulliLogConcavity
import KiwiLean.R552.MatchingCentralAtom
import KiwiLean.R552.TiltedLogMoments

/-! # The central atom of the actual Bernoulli tilt -/

set_option autoImplicit false

open Set Finset Polynomial
open scoped BigOperators Classical
noncomputable section
namespace KiwiLean.R552

theorem bernoulliPGF_centralAtom {s : Multiset ℝ}
    (hs : ∀ a ∈ s, 0 < a ∧ a < 1) {k : ℕ} (hk : 0 < k) (hkM : k ≤ s.card)
    (hMean : bernoulliMean s = (k:ℝ)) :
    Real.exp (-1)/(2*(2+Real.sqrt (bernoulliVariance s))) ≤ (bernoulliPGF s).coeff k := by
  let R := bernoulliPGF s
  obtain ⟨h0,h1,h2,_⟩ := bernoulliPGF_moments s
  have H0 : ∑ i ∈ Finset.range (s.card+1), R.coeff i = 1 := by
    simpa only [finiteMoment,pow_zero,mul_one] using h0
  have H1 : ∑ i ∈ Finset.range (s.card+1), R.coeff i*(i:ℝ) = k := by
    simpa only [finiteMoment,pow_one,hMean] using h1
  have H2 : ∑ i ∈ Finset.range (s.card+1), R.coeff i*(i:ℝ)^2 =
      (k:ℝ)^2+bernoulliVariance s := by simpa only [finiteMoment,hMean] using h2
  have hV : bernoulliVariance s =
      ∑ i ∈ Finset.range (s.card+1), R.coeff i*((i:ℝ)-k)^2 := by
    calc
      _ = (∑ i ∈ Finset.range (s.card+1), R.coeff i*(i:ℝ)^2) -
          2*(k:ℝ)*(∑ i ∈ Finset.range (s.card+1), R.coeff i*(i:ℝ)) +
          (k:ℝ)^2*(∑ i ∈ Finset.range (s.card+1), R.coeff i) := by
            rw [H0,H1,H2]
            ring
      _ = _ := by
        simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
  apply centralAtom_of_logConcave R.coeff hk hkM ?_ ?_ H0 H1 hV
  · intro j hj
    simpa only [integerCoeff,Int.natCast_nonneg,ite_eq_left,Int.toNat_natCast] using
      bernoulliCoeff_pos s hs (j := (j:ℤ)) (by positivity) (by exact_mod_cast hj)
  · intro j hj
    have H := bernoulliCoeff_logConcave s hs ((j:ℕ)+1:ℤ)
    rw [show (j:ℤ)+1-1=(j:ℤ) by omega,← Int.natCast_succ,
      ← Int.natCast_succ] at H
    simpa only [integerCoeff,Int.natCast_nonneg,ite_eq_left,Int.toNat_natCast] using H

theorem bernoulliPGF_coeff_le_one {s : Multiset ℝ}
    (hs : ∀ a ∈ s, 0 ≤ a ∧ a ≤ 1) (k : ℕ) :
    (bernoulliPGF s).coeff k ≤ 1 := by
  by_cases hk : k ≤ s.card
  · have H0 := (bernoulliPGF_moments s).1
    rw [finiteMoment] at H0
    simp only [pow_zero,mul_one] at H0
    rw [← H0]
    apply Finset.single_le_sum (f := fun i => (bernoulliPGF s).coeff i) ?_
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    intro j _
    simpa only [integerCoeff,Int.natCast_nonneg,ite_eq_left,Int.toNat_natCast] using
      bernoulliCoeff_nonneg s hs (j:ℤ)
  · have H := (bernoulliPGF_degree_le s).trans_lt (Nat.lt_of_not_ge hk)
    rw [coeff_eq_zero_of_natDegree_lt H]
    norm_num

#print axioms bernoulliPGF_centralAtom
#print axioms bernoulliPGF_coeff_le_one

end KiwiLean.R552

