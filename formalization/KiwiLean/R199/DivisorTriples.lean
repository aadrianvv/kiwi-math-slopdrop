import KiwiLean.R199.Bonferroni

/-!
# Third pointwise parity inequality, including repeated prime factors

For an integer with negative sign, each ordered pair of marks dividing
the integer can be extended by a third. In all cases a pair can be
extended by every distinct marked divisor other than its two entries.
These two facts suffice even without squarefreeness, at a cost bounded
by twice the number of marked prime squares.
-/

namespace KiwiLean.R199.Crossing

open Finset
noncomputable section

def tripleWeight (P : Finset ℕ) (n : ℕ) :=
  ∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ P, if p*(q*r) ∣ n then (1:ℝ) else 0

private theorem triple_negative {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime)
    {n : ℕ} (pos : 0 < n) (neg : (Sign.mark P).value n = -1) :
    pairWeight P n ≤ tripleWeight P n := by
  apply sum_le_sum
  intro p hp
  apply sum_le_sum
  intro q hq
  rw [sum_boole]
  split
  · rename_i d
    have pq := Nat.mul_pos (pr p hp).pos (pr q hq).pos
    have sign := (Sign.mark P).mul (p*q) (n/(p*q)) pq.ne'
      (Nat.div_pos (Nat.le_of_dvd pos d) pq).ne'
    rw [Nat.mul_div_cancel' d, neg, Sign.mul _ _ _ (pr p hp).ne_zero (pr q hq).ne_zero,
      Sign.mark_prime _ (pr p hp), Sign.mark_prime _ (pr q hq),
      ite_eq_left hp, ite_eq_left hq] at sign
    obtain ⟨r, hr, div⟩ := mark_negative (P := P) (n := n/(p*q)) (by linarith)
    have all : p*(q*r) ∣ n := by
      rw [← mul_assoc]
      exact (Nat.mul_dvd_mul_left _ div).trans (dvd_of_eq (Nat.mul_div_cancel' d))
    exact_mod_cast card_pos.mpr ⟨r,mem_filter.mpr ⟨hr,all⟩⟩
  · positivity

private theorem triple_distinct {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime) (n : ℕ) :
    pairWeight P n * (weight P n - 2) ≤ tripleWeight P n := by
  unfold pairWeight
  rw [sum_mul]
  apply sum_le_sum
  intro p hp
  rw [sum_mul]
  apply sum_le_sum
  intro q hq
  split
  · rename_i d
    rw [one_mul]
    have bound (r : ℕ) (hr : r ∈ P) :
        (if r ∣ n then (1:ℝ) else 0) ≤ (if p*(q*r) ∣ n then 1 else 0) +
          (if r = p then 1 else 0) + (if r = q then 1 else 0) := by
      by_cases rp : r = p
      · rw [ite_eq_left rp]; split_ifs <;> norm_num
      by_cases rq : r = q
      · rw [ite_eq_left rq]; split_ifs <;> norm_num
      have cp := (Nat.coprime_primes (pr r hr) (pr p hp)).mpr rp
      have cq := (Nat.coprime_primes (pr r hr) (pr q hq)).mpr rq
      by_cases div : r ∣ n
      · have prod : p*(q*r) ∣ n := by
          rw [← mul_assoc]
          exact (cp.mul_right cq).symm.mul_dvd_of_dvd_of_dvd d div
        simp [rp,rq,prod,div]
      · simp [div,rp,rq]
        split <;> norm_num
    have lo := sum_le_sum bound
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq',
      ite_eq_left hp, ite_eq_left hq] at lo
    unfold weight
    linarith
  · rw [zero_mul, sum_boole]; positivity

private theorem scalar {w s c d h : ℝ} (neg : h = 1 ∨ h = -1)
    (integer : w ≤ 2 ∨ 3 ≤ w) (nn : 0 ≤ w) (sq : 0 ≤ s) (tr : 0 ≤ d)
    (pairs : c = w*(w-1) + s) (distinct : c*(w-2) ≤ d)
    (oddCase : h = -1 → 1 ≤ w ∧ c ≤ d) :
    1 - 2*w + 2*c - (4/3)*d - 2*s ≤ h := by
  rcases integer with small|big
  · rcases neg with h₁|h₁
    · nlinarith
    · obtain ⟨lo, step⟩ := oddCase h₁
      nlinarith
  · have ge : w-1 ≤ 2*c := by nlinarith
    have h₁ : -1 ≤ h := neg.elim (fun h => by linarith) (fun h => by linarith)
    nlinarith [mul_le_mul_of_nonneg_right ge (sub_nonneg.mpr big)]

theorem triple_point_lower {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime)
    {n : ℕ} (pos : 0 < n) :
    1 - 2*weight P n + 2*pairWeight P n - (4/3)*tripleWeight P n -
      2*squareWeight P n ≤ (Sign.mark P).value n := by
  have int : weight P n ≤ 2 ∨ 3 ≤ weight P n := by
    rw [weight, sum_boole]
    exact_mod_cast (show (P.filter (· ∣ n)).card ≤ 2 ∨ 3 ≤ (P.filter (· ∣ n)).card by omega)
  apply scalar ((Sign.mark P).unit n) int
  · rw [weight,sum_boole]; positivity
  · rw [squareWeight,sum_boole]; positivity
  · unfold tripleWeight
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by rw [sum_boole]; positivity
  · exact pair_formula pr n
  · exact triple_distinct pr n
  · exact fun h => ⟨weight_ge_one h,triple_negative pr pos h⟩

end
end KiwiLean.R199.Crossing
