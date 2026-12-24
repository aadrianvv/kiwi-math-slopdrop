import KiwiLean.R199.DivisorVariance

/-!
# Words in a finite set of primes

Words retain multiplicity. Their total length on an initial segment
is bounded by twice the reciprocal mass times the segment length,
using all prime powers and no squarefreeness restriction.
-/

namespace KiwiLean.R199

open Finset
noncomputable section

def primeWord (P : Finset ℕ) (n : ℕ) : List ℕ :=
  n.primeFactorsList.filter fun p => p ∈ P

theorem mem_primeWord {P : Finset ℕ} {n p : ℕ} :
    p ∈ primeWord P n ↔ p ∈ n.primeFactorsList ∧ p ∈ P := by
  simp only [primeWord, List.mem_filter, decide_eq_true_eq]

theorem primeWord_dvd (P : Finset ℕ) {n : ℕ} (hn : n ≠ 0) : (primeWord P n).prod ∣ n :=
  List.filter_sublist.prod_dvd_prod.trans (dvd_of_eq (Nat.prod_primeFactorsList hn))

theorem primeWord_mul (P : Finset ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (primeWord P (a*b)).Perm (primeWord P a ++ primeWord P b) := by
  simpa only [primeWord, List.filter_append] using
    (Nat.perm_primeFactorsList_mul ha hb).filter fun p => decide (p ∈ P)

theorem primeWord_length (P : Finset ℕ) (n : ℕ) :
    (primeWord P n).length = ∑ p ∈ P, n.factorization p := by
  simp only [primeWord, ← Nat.primeFactorsList_count_eq]
  generalize n.primeFactorsList = l
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.count_cons, beq_iff_eq, sum_add_distrib, sum_ite_eq]
    by_cases h : p ∈ P <;> simp [h, ih]

theorem multiples_bound (N p : ℕ) :
    ((multiples (segment N) p).card:ℝ) ≤ N*(p:ℝ)⁻¹ := by
  have he := multiples_card (N:ℝ) p
  rw [Nat.floor_natCast] at he
  rw [he, ← div_eq_mul_inv]
  exact Nat.floor_le (by positivity)

private theorem valuation_bound (N : ℕ) {p : ℕ} (hp : p.Prime) :
    ∑ n ∈ segment N, (n.factorization p:ℝ) ≤ N*(2*(p:ℝ)⁻¹) := by
  let I := Ico 1 (N+1)
  have he (n : ℕ) (hn : n ∈ segment N) :
      (n.factorization p:ℝ) = ∑ i ∈ I, if p^i ∣ n then (1:ℝ) else 0 := by
    obtain ⟨pos, le⟩ := mem_Icc.mp hn
    have big : n < p^(N+1) := (le.trans (Nat.le_succ N)).trans_lt
      (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _))
    rw [Nat.factorization_eq_card_pow_dvd_of_lt hp pos big, ← sum_filter]
    simp [I]
  rw [sum_congr rfl he, sum_comm]
  calc
    _ ≤ ∑ i ∈ I, (N:ℝ) * ((p:ℝ)⁻¹)^i := by
      apply sum_le_sum
      intro i _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      simpa only [multiples, Nat.cast_pow, ← inv_pow] using multiples_bound N (p^i)
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have half : (p:ℝ)⁻¹ ≤ 1/2 := by
        rw [← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)
      have lt : (p:ℝ)⁻¹ < 1 := by linarith
      rw [geom_sum_Ico lt.ne (Nat.le_add_left _ _), pow_one,
        div_le_iff_of_neg (sub_neg.mpr lt)]
      nlinarith [show 0 ≤ (p:ℝ)⁻¹ by positivity,
        show 0 ≤ ((p:ℝ)⁻¹)^(N+1) by positivity]

theorem total_length {P : Finset ℕ} (prime : ∀ p ∈ P, p.Prime) (N : ℕ) :
    ∑ n ∈ segment N, ((primeWord P n).length:ℝ) ≤ N*(2*mass P) := by
  simp_rw [primeWord_length, Nat.cast_sum]
  rw [sum_comm, mass, mul_sum, mul_sum]
  exact sum_le_sum fun p hp => valuation_bound N (prime p hp)

def longWords (P : Finset ℕ) (N K : ℕ) :=
  (segment N).filter fun n => K < (primeWord P n).length

theorem longWords_bound {P : Finset ℕ} (prime : ∀ p ∈ P, p.Prime)
    {C ε : ℝ} (m : mass P ≤ C) (N K : ℕ) (kpos : 0 < K) (big : 2*C ≤ ε*K) :
    ((longWords P N K).card : ℝ) ≤ ε*N := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < K by exact_mod_cast kpos)
  calc
    _ = ∑ _n ∈ longWords P N K, (K:ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ longWords P N K, ((primeWord P n).length:ℝ) :=
      sum_le_sum fun _ hn => Nat.cast_le.mpr (mem_filter.mp hn).2.le
    _ ≤ ∑ n ∈ segment N, ((primeWord P n).length:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ ≤ _ := (total_length prime N).trans (by
      have h : 2*mass P ≤ ε*K := by linarith
      linarith [mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ N by positivity)])

end
end KiwiLean.R199
