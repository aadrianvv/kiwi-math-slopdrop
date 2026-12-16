import KiwiLean.R199.CrossingData

/-!
# Pointwise parity inequalities

The ordered pair count includes the diagonal exactly when a square
divides n. No squarefree replacement is needed for either of the
first two bounds.
-/

namespace KiwiLean.R199.Crossing

open Finset
noncomputable section

def pairWeight (P : Finset ℕ) (n : ℕ) :=
  ∑ p ∈ P, ∑ q ∈ P, if p*q ∣ n then (1:ℝ) else 0

def squareWeight (P : Finset ℕ) (n : ℕ) :=
  ∑ p ∈ P, if p*p ∣ n then (1:ℝ) else 0

theorem pair_formula {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime) (n : ℕ) :
    pairWeight P n = weight P n * (weight P n - 1) + squareWeight P n := by
  have one (p : ℕ) (hp : p ∈ P) :
      (∑ q ∈ P, if p*q ∣ n then (1:ℝ) else 0) =
        (if p ∣ n then weight P n - 1 else 0) + (if p*p ∣ n then 1 else 0) := by
    by_cases d : p ∣ n
    · rw [ite_eq_left d]
      have he : weight P n - 1 =
          ∑ q ∈ P, ((if q ∣ n then (1:ℝ) else 0) - if q = p then 1 else 0) := by
        rw [sum_sub_distrib, sum_ite_eq', ite_eq_left hp]; rfl
      have hh : (if p*p ∣ n then (1:ℝ) else 0) =
          ∑ q ∈ P, if q = p then (if p*p ∣ n then (1:ℝ) else 0) else 0 := by
        rw [sum_ite_eq', ite_eq_left hp]
      rw [he, hh, ← sum_add_distrib]
      apply sum_congr rfl
      intro q hq
      by_cases e : q = p
      · subst q; simp [d]
      · have cop := (Nat.coprime_primes (pr p hp) (pr q hq)).mpr (Ne.symm e)
        have iff : p*q ∣ n ↔ q ∣ n := ⟨fun h => (dvd_mul_left _ _).trans h,
          fun h => cop.mul_dvd_of_dvd_of_dvd d h⟩
        simp [e, iff]
    · have off (q : ℕ) : ¬ p*q ∣ n := fun h => d ((dvd_mul_right _ _).trans h)
      simp [d, off]
  unfold pairWeight
  rw [sum_congr rfl one, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  have hw : weight P n = ((P.filter (· ∣ n)).card : ℝ) := by rw [weight, sum_boole]
  rw [hw]; rfl

theorem mark_negative {P : Finset ℕ} {n : ℕ} (neg : (Sign.mark P).value n = -1) :
    ∃ p ∈ P, p ∣ n := by
  by_contra! h
  have empty : primeWord P n = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨mem, inP⟩ := mem_primeWord.mp hp
    exact h p inP (Nat.dvd_of_mem_primeFactorsList mem)
  norm_num [Sign.mark, empty] at neg

theorem weight_ge_one {P : Finset ℕ} {n : ℕ} (neg : (Sign.mark P).value n = -1) :
    1 ≤ weight P n := by
  obtain ⟨p,hp,d⟩ := mark_negative neg
  rw [weight, sum_boole]
  exact_mod_cast card_pos.mpr ⟨p, mem_filter.mpr ⟨hp,d⟩⟩

theorem single_point_lower (P : Finset ℕ) (n : ℕ) :
    1 - 2*weight P n ≤ (Sign.mark P).value n := by
  rcases (Sign.mark P).unit n with h|h
  · have nn : 0 ≤ weight P n := by rw [weight,sum_boole]; positivity
    linarith
  · linarith [weight_ge_one h]

theorem single_point_upper {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime)
    {n : ℕ} (pos : 0 < n) :
    (Sign.mark P).value n ≤ 1 - 2*weight P n + 2*pairWeight P n := by
  rcases (Sign.mark P).unit n with h|h
  · have lower (p : ℕ) (hp : p ∈ P) :
        (if p ∣ n then (1:ℝ) else 0) ≤ ∑ q ∈ P, if p*q ∣ n then (1:ℝ) else 0 := by
      rw [sum_boole]
      split
      · rename_i d
        have sign := (Sign.mark P).mul p (n/p) (pr p hp).ne_zero
          (Nat.div_pos (Nat.le_of_dvd pos d) (pr p hp).pos).ne'
        rw [Nat.mul_div_cancel' d, h, Sign.mark_prime _ (pr p hp), ite_eq_left hp] at sign
        obtain ⟨q,hq,div⟩ := mark_negative (P := P) (n := n/p) (by linarith)
        have both := (Nat.mul_dvd_mul_left p div).trans (dvd_of_eq (Nat.mul_div_cancel' d))
        exact_mod_cast card_pos.mpr ⟨q,mem_filter.mpr ⟨hq,both⟩⟩
      · positivity
    have le : weight P n ≤ pairWeight P n := sum_le_sum lower
    linarith
  · have nn : 0 ≤ squareWeight P n := by rw [squareWeight,sum_boole]; positivity
    nlinarith [pair_formula pr n, sq_nonneg (weight P n - 1)]

end
end KiwiLean.R199.Crossing
