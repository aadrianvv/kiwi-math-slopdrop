module

public import KiwiLean.P16a.QuantileDiscard
public import Mathlib.NumberTheory.Primorial

/-! An upper Mertens estimate by counting prime divisors with weight
log p and then using discrete partial summation. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset Real
noncomputable section

namespace OmegaUpper

private def weighted (n : ℕ) := ∑ p ∈ Nat.primesLE n, log p * (p:ℝ)⁻¹

private lemma prime_log_sum (n : ℕ) :
    ∑ p ∈ Nat.primesLE n, log p ≤ n * log 4 := by
  have hh : (primorial n : ℝ) ≤ (4:ℝ)^n := by exact_mod_cast primorial_le_four_pow n
  have hl := log_le_log (Nat.cast_pos.mpr (primorial_pos n)) hh
  rw [primorial_eq_prod_primesLE, Nat.cast_prod, log_prod (f := fun p : ℕ => (p:ℝ))
    (fun p hp => (Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos : (0:ℝ) < p).ne'),
    log_pow] at hl
  exact hl

private lemma divisor_log_sum (n : ℕ) :
    ∑ p ∈ Nat.primesLE n, ((n/p:ℕ):ℝ) * log p ≤ n * log n := by
  have he (p : ℕ) : ((n/p:ℕ):ℝ) * log p =
      ∑ x ∈ Icc 1 n, if p ∣ x then log p else 0 := by
    have hu : (Icc 1 n).filter (fun x => p ∣ x) =
        (range n.succ).filter (fun x => x ≠ 0 ∧ p ∣ x) := by
      ext x
      simp only [mem_filter,mem_Icc,mem_range]
      omega
    rw [← sum_filter,sum_const,nsmul_eq_mul,hu,Nat.card_multiples']
  simp_rw [he]
  rw [sum_comm]
  apply le_trans (b := ∑ _ ∈ Icc 1 n, log n)
  · apply sum_le_sum
    intro x hx
    obtain ⟨hx₁,hxn⟩ := mem_Icc.mp hx
    have hs : (Nat.primesLE n).filter (fun p => p ∣ x) = x.primeFactors := by
      ext p
      rw [mem_filter,Nat.mem_primesLE,Nat.mem_primeFactors]
      exact ⟨fun h => ⟨h.1.2,h.2,by omega⟩,
        fun h => ⟨⟨(Nat.le_of_dvd hx₁ h.2.1).trans hxn,h.1⟩,h.2.1⟩⟩
    rw [← sum_filter,hs,← log_prod (f := fun p : ℕ => (p:ℝ))
      (fun p hp => (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos : (0:ℝ) < p).ne'),
      ← Nat.cast_prod]
    exact log_le_log (Nat.cast_pos.mpr (prod_pos fun p hp =>
      (Nat.prime_of_mem_primeFactors hp).pos))
      (Nat.cast_le.mpr ((Nat.le_of_dvd hx₁ (Nat.prod_primeFactors_dvd x)).trans hxn))
  simp

/-- Rounding the counts of multiples costs at most log 4 after normalization. -/
private lemma weighted_upper {n : ℕ} (hn : 0 < n) :
    weighted n ≤ log n + log 4 := by
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n)).mp
  rw [mul_add]
  refine le_trans ?_ (add_le_add (divisor_log_sum n) (prime_log_sum n))
  rw [weighted,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have hpr := Nat.prime_of_mem_primesLE hp
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hpr.pos
  have hh : (n:ℝ) / p ≤ ((n/p:ℕ):ℝ) + 1 := by
    rw [div_le_iff₀ hp',add_mul,one_mul]
    exact_mod_cast (Nat.lt_div_mul_add (a := n) hpr.pos).le
  rw [mul_left_comm,← div_eq_mul_inv,← add_one_mul,mul_comm (log p)]
  exact mul_le_mul_of_nonneg_right hh (log_nonneg (Nat.one_le_cast.mpr hpr.one_le))

private def correction (n : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesLE n, (p:ℝ)⁻¹) - (weighted n - log 4) / log n - log (log n)

private lemma partial_step {n : ℕ} (hn : 2 ≤ n) : correction (n+1) ≤ correction n := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hl := log_pos hn'
  have hu := log_pos (by linarith : 1 < (n:ℝ)+1)
  have he : (∑ p ∈ Nat.primesLE (n+1), (p:ℝ)⁻¹) - (weighted (n+1) - log 4) / log ((n:ℝ)+1)
      = (∑ p ∈ Nat.primesLE n, (p:ℝ)⁻¹) - (weighted n - log 4) / log ((n:ℝ)+1) := by
    unfold weighted
    rw [Nat.primesLE_succ]
    split
    · rw [sum_insert (Nat.notMem_primesLE _),sum_insert (Nat.notMem_primesLE _),
        Nat.cast_succ,add_sub_assoc _ _ (log 4),add_div,mul_div_cancel_left₀ _ hu.ne']
      ring
    rfl
  have hs : 0 ≤ (log n)⁻¹ - (log ((n:ℝ)+1))⁻¹ := sub_nonneg.mpr
    (inv_anti₀ hl (log_le_log (by linarith) (by linarith)))
  have h₁ := mul_le_mul_of_nonneg_right
    (sub_le_iff_le_add.mpr (weighted_upper (by omega : 0 < n))) hs
  rw [mul_sub (log n),mul_inv_cancel₀ hl.ne'] at h₁
  have h₂ := one_sub_inv_le_log_of_pos (div_pos hu hl)
  rw [inv_div,log_div hu.ne' hl.ne',div_eq_mul_inv] at h₂
  rw [correction,correction, Nat.cast_succ,he]
  simp only [div_eq_mul_inv]
  linarith only [h₁,h₂]

theorem prime_inverse_upper :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∑ p ∈ Nat.primesLE n, (p:ℝ)⁻¹ ≤ log (log n) + C := by
  refine ⟨correction 2 + 1, fun n hn => ?_⟩
  have h : correction n ≤ correction 2 := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (partial_step hn).trans ih
  have hl := log_pos (by exact_mod_cast hn : 1 < (n:ℝ))
  have hw := (div_le_one hl).mpr (sub_le_iff_le_add.mpr (weighted_upper (by omega : 0 < n)))
  rw [correction] at h
  linarith only [h,hw]

end OmegaUpper
end
end KiwiLean.P16a
