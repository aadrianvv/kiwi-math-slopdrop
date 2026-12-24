import KiwiLean.R199.PrimeWindows
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Simultaneous prime windows outside arbitrary exceptional sets

A fixed number of logarithmic bands suffices for two separately
translated windows to contain allowed primes at the same index.
The forbidden sets can depend on both translations.
-/

namespace KiwiLean.R199.PrimeWindows

open Finset Filter Real
noncomputable section

private theorem disjoint_windows {a : ℝ} (pos : 0 < a) {i j : ℕ} (lt : i < j) :
    Disjoint (window (a*3^i)) (window (a*3^j)) := by
  apply disjoint_left.mpr
  intro p hp hq
  have hi := (mem (by positivity) hp).2.2
  have lo := (mem (by positivity) hq).2.1
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (show (1:ℝ) ≤ 3 by norm_num)
    (show i+1 ≤ j from lt)) pos.le
  rw [pow_succ] at h
  linarith [show 0 < a*3^i by positivity]

private theorem total_forbidden {a : ℝ} (pos : 0 < a) (P I : Finset ℕ) :
    ∑ i ∈ I, mass (window (a*3^i) ∩ P) ≤ mass P := by
  let w := fun i : ℕ => window (a*3^i) ∩ P
  have disjoint : (I:Set ℕ).PairwiseDisjoint w := by
    intro i _ j _ ne
    have e : Disjoint (window (a*3^i)) (window (a*3^j)) := by
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact disjoint_windows pos lt
      · exact (disjoint_windows pos gt).symm
    exact e.mono (inter_subset_left) (inter_subset_left)
  have sub : I.biUnion w ⊆ P := by
    intro p hp
    obtain ⟨i, _, mem⟩ := mem_biUnion.mp hp
    exact (mem_inter.mp mem).2
  have h := mass_mono sub
  rw [mass, sum_biUnion disjoint] at h
  exact h

private theorem harmonic_block {J K : ℕ} (jpos : 1 ≤ J) (kpos : 1 ≤ K) :
    log K - 1 ≤ ∑ i ∈ Ioc J (K*J), (i:ℝ)⁻¹ := by
  have sub : Icc 1 J ⊆ Icc 1 (K*J) :=
    Icc_subset_Icc_right (Nat.le_mul_of_pos_left _ kpos)
  have eq : Icc 1 (K*J) \ Icc 1 J = Ioc J (K*J) := by
    ext i
    rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have sum := sum_sdiff (f := fun i : ℕ => (i:ℝ)⁻¹) sub
  rw [eq] at sum
  have up := harmonic_le_one_add_log J
  have low := log_add_one_le_harmonic (K*J)
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at up low
  have pp : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K from kpos)
  have qp : 0 < (J:ℝ) := by exact_mod_cast (show 0 < J from jpos)
  have small : log ((K:ℝ)*J) ≤ log ((K:ℝ)*J+1) :=
    log_le_log (by positivity) (by linarith)
  rw [log_mul pp.ne' qp.ne'] at small
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul] at low
  linarith

def Synchronized (K J : ℕ) : Prop :=
  ∀ (a b : ℝ), 1 ≤ a → a ≤ 3^J → 1 ≤ b → b ≤ 3^J →
    ∀ P Q : Finset ℕ, mass P ≤ 240000 → mass Q ≤ 240000 →
      ∃ (R : ℝ) (p q : ℕ), 1 ≤ R ∧ R ≤ 3^(K*J) ∧
        p.Prime ∧ q.Prime ∧ p ∉ P ∧ q ∉ Q ∧
        a*R ≤ p ∧ (p:ℝ) ≤ 101/50*(a*R) ∧ b*R ≤ q ∧ (q:ℝ) ≤ 101/50*(b*R)

theorem exists_synchronized : ∃ K : ℕ, 1 ≤ K ∧ ∀ᶠ J : ℕ in atTop, Synchronized K J := by
  obtain ⟨K, high, kpos⟩ := (((Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_gt_atTop (1+3600*480000))).and (eventually_ge_atTop 1)).exists
  change 1 + 3600*480000 < log K at high
  refine ⟨K, kpos, ?_⟩
  obtain ⟨M, mass_window⟩ := eventually_atTop.mp eventually_mass
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop 1] with J big jpos
  intro a b alo ahi blo bhi P Q pbad qbad
  have ap := zero_lt_one.trans_le alo
  have bp := zero_lt_one.trans_le blo
  let I := Ioc J (K*J)
  by_contra fail
  have bound (i : ℕ) (hi : i ∈ I) :
      (i:ℝ)⁻¹ ≤ 3600 * (mass (window (a*3^i) ∩ P) + mass (window (b*3^i) ∩ Q)) := by
    obtain ⟨lo, up⟩ := mem_Ioc.mp hi
    have mid := mass_window i (big.trans lo.le)
    have scale := pow_le_pow_right₀ (show (1:ℝ) ≤ 3 by norm_num) lo.le
    by_cases pa : window (a*3^i) ⊆ P
    · rw [inter_eq_left.mpr pa]
      exact (mid a alo (ahi.trans scale)).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mass_nonneg _)) (by norm_num))
    by_cases qb : window (b*3^i) ⊆ Q
    · rw [inter_eq_left.mpr qb]
      exact (mid b blo (bhi.trans scale)).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (mass_nonneg _)) (by norm_num))
    obtain ⟨p, hp, outp⟩ := not_subset.mp pa
    obtain ⟨q, hq, outq⟩ := not_subset.mp qb
    obtain ⟨primep, lowerp, upperp⟩ := mem (by positivity) hp
    obtain ⟨primeq, lowerq, upperq⟩ := mem (by positivity) hq
    exact (fail ⟨3^i, p, q, one_le_pow₀ (by norm_num), pow_le_pow_right₀ (by norm_num) up,
      primep, primeq, outp, outq, lowerp.le, upperp, lowerq.le, upperq⟩).elim
  have combined := (harmonic_block jpos kpos).trans (sum_le_sum bound)
  rw [← mul_sum, sum_add_distrib] at combined
  have p := (total_forbidden ap P I).trans pbad
  have q := (total_forbidden bp Q I).trans qbad
  unfold I at p q
  linarith

end
end KiwiLean.R199.PrimeWindows
