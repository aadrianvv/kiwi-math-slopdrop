import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Chebyshev

/-!
# R199: a uniform first Mertens estimate

Factor the factorial, apply the elementary Legendre bounds, and
telescope the prime-power error against (log t + 2)/t. This gives
the explicit bound 4 for real endpoints, without a prime number theorem.
-/

namespace KiwiLean.R199.Mertens

open Finset Real
noncomputable section

def weighted (x : ℝ) : ℝ := ∑ p ∈ Nat.primesLE ⌊x⌋₊, log p / p

private theorem factorial_log (n : ℕ) :
    log n.factorial = ∑ p ∈ Nat.primesLE n, (n.factorial.factorization p:ℝ) * log p := by
  have he : n.factorial.primeFactors = Nat.primesLE n := by
    ext p
    rw [Nat.mem_primeFactors,Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.dvd_factorial.mp h.2.1,h.1⟩,
      fun h => ⟨h.2,h.2.dvd_factorial.mpr h.1,Nat.factorial_ne_zero _⟩⟩
  have h := Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero n)
  rw [he] at h
  conv_lhs => rw [h,Nat.cast_prod]
  rw [Real.log_prod]
  · simp [Real.log_pow]
  · intro p hp
    have := (Nat.prime_of_mem_primesLE hp).pos
    positivity

private theorem valuation_lower (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (n:ℝ)/p - 1 ≤ n.factorial.factorization p := by
  have h : n/p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (by omega : Nat.log p n < Nat.log p n + 2)]
    simpa only [pow_one] using single_le_sum (f := fun i : ℕ => n / p ^ i)
      (fun _ _ => Nat.zero_le _) (show 1 ∈ Ico 1 (Nat.log p n + 2) by simp)
  have f := Nat.lt_floor_add_one ((n:ℝ)/p)
  rw [Nat.floor_div_natCast,Nat.floor_natCast] at f
  exact le_trans (by linarith : (n:ℝ)/p-1 ≤ ((n/p:ℕ):ℝ)) (Nat.cast_le.mpr h)

private def correction (i : ℕ) : ℝ := (log i+2)/i

private theorem step {p : ℕ} (hp : 2 ≤ p) :
    log p / ((p:ℝ)-1) - log p / p ≤ correction (p-1) - correction p := by
  have pp : (2:ℝ) ≤ p := by exact_mod_cast hp
  have a : (0:ℝ) < p := by linarith
  have b : 0 < (p:ℝ)-1 := by linarith
  have hh := log_le_sub_one_of_pos (div_pos a b)
  rw [Real.log_div a.ne' b.ne'] at hh
  have hi : log p - log ((p:ℝ)-1) ≤ 2/p := by
    refine hh.trans ?_
    field_simp
    linarith
  unfold correction
  rw [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
  rw [le_div_iff₀ a] at hi
  field_simp
  linarith

private theorem correction_sum {n : ℕ} (hn : 1 ≤ n) :
    ∑ p ∈ Nat.primesLE n, (log p / ((p:ℝ)-1) - log p / p) ≤ 2 := by
  have sub : Nat.primesLE n ⊆ Ico 2 (n+1) :=
    fun p hp => mem_Ico.mpr ⟨Nat.two_le_of_mem_primesLE hp,
      Nat.lt_succ_iff.mpr (Nat.le_of_mem_primesLE hp)⟩
  have nn (p : ℕ) (hp : p ∈ Ico 2 (n+1)) :
      0 ≤ log p / ((p:ℝ)-1) - log p / p := by
    have h : (2:ℝ) ≤ p := by exact_mod_cast (mem_Ico.mp hp).1
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left (log_nonneg (by linarith))
      (by linarith) (by linarith))
  refine (sum_le_sum_of_subset_of_nonneg sub (fun p hp _ => nn p hp)).trans ?_
  refine (sum_le_sum (fun p hp => step (mem_Ico.mp hp).1)).trans ?_
  have hsum : ∑ p ∈ Ico 2 (n+1), (correction (p-1)-correction p) =
      correction 1 - correction n := by
    rw [← sum_Ico_add' _ 1 n 1]
    simp only [Nat.add_sub_cancel]
    simp_rw [← neg_sub (correction (_+1)) (correction _)]
    rw [sum_neg_distrib,sum_Ico_sub correction hn,neg_sub]
  rw [hsum]
  have hlog := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have hc : 0 ≤ correction n := by unfold correction; positivity
  rw [show correction 1 = 2 by simp [correction]]
  linarith

private theorem weighted_nat {n : ℕ} (hn : 1 ≤ n) :
    |weighted n - log n| ≤ 3 := by
  have pos : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have logpos := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have hf : n * log n - n ≤ log n.factorial := by
    have hpi := log_nonneg (show (1:ℝ) ≤ 2*π by linarith [Real.pi_gt_three])
    linarith [Stirling.le_log_factorial_stirling (n := n) (by omega)]
  have hg : log n.factorial ≤ n * log n := by
    have h := log_le_log (show (0:ℝ) < n.factorial by positivity)
      (Nat.cast_le.mpr (Nat.factorial_le_pow n))
    rwa [Nat.cast_pow,Real.log_pow] at h
  rw [factorial_log] at hf hg
  have lower (p : ℕ) (hp : p ∈ Nat.primesLE n) :
      n * (log p / p) - log p ≤ (n.factorial.factorization p:ℝ) * log p := by
    have pr := Nat.prime_of_mem_primesLE hp
    have lp := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast pr.one_le)
    convert mul_le_mul_of_nonneg_right (valuation_lower n pr) lp using 1
    ring
  have upper (p : ℕ) (hp : p ∈ Nat.primesLE n) :
      (n.factorial.factorization p:ℝ) * log p ≤ n * (log p / ((p:ℝ)-1)) := by
    have pr := Nat.prime_of_mem_primesLE hp
    have lp := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast pr.one_le)
    have h := (Nat.cast_le.mpr (Nat.factorization_factorial_le_div_pred pr n)).trans
      (Nat.cast_div_le (α := ℝ))
    rw [Nat.cast_sub pr.one_le,Nat.cast_one] at h
    convert mul_le_mul_of_nonneg_right h lp using 1
    ring
  have l := (sum_le_sum lower).trans hg
  have u := hf.trans (sum_le_sum upper)
  have theta := Chebyshev.theta_le_log4_mul_x pos.le
  have err := correction_sum hn
  rw [Chebyshev.theta_eq_sum_primesLE_log] at theta
  rw [sum_sub_distrib] at err
  rw [sum_sub_distrib,← mul_sum] at l
  rw [← mul_sum] at u
  rw [weighted,Nat.floor_natCast,abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ pos
  · linarith [mul_le_mul_of_nonneg_left err pos.le]
  · linarith [mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos
      (show (0:ℝ) < 4 by norm_num)) pos.le]

theorem weighted_bound {x : ℝ} (hx : 1 ≤ x) : |weighted x - log x| ≤ 4 := by
  have hn := (Nat.one_le_floor_iff x).mpr hx
  have a : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hn
  have b := zero_lt_one.trans_le hx
  have c := zero_lt_one.trans_le a
  have h := log_le_log c (Nat.floor_le b.le)
  have l := log_le_sub_one_of_pos (div_pos b c)
  rw [Real.log_div b.ne' c.ne'] at l
  have hs : x / ⌊x⌋₊ ≤ (2:ℝ) := (div_le_iff₀ c).mpr (by linarith [Nat.lt_floor_add_one x])
  have he := abs_le.mp (weighted_nat hn)
  rw [weighted,Nat.floor_natCast] at he
  rw [weighted,abs_le]
  constructor <;> linarith

end
end KiwiLean.R199.Mertens
