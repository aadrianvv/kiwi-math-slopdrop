module

public import KiwiLean.Wave50_8Support.Wave50_8OffList
public import KiwiLean.Wave50_8Support.Wave50_8Divisors

@[expose] public section

open scoped BigOperators
open Real
namespace KiwiLean.Wave50_8

theorem divisor_count_real (n : ℕ) : (n.divisors.card : ℝ) ≤ 2*(n:ℝ)^(1/2:ℝ) := by
  rw [← sqrt_eq_rpow]
  have H := divisor_count_elementary n
  have K : (↑n.sqrt:ℝ) ≤ √(n:ℝ) :=
    le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n)
  have L : (n.divisors.card:ℝ) ≤ 2*(n.sqrt:ℝ) := by exact_mod_cast H
  linarith

/-- Uniform off-list divisor correction, using only elementary counting
of divisors and the per-character published inequality. -/
theorem offList_divisor_sum (n : ℕ) (hn : 1 ≤ n) (C : ℝ) (hC : 0 ≤ C)
    (f : ℝ) (hf : (n:ℝ)^3/12 ≤ f) (g : ℕ → ℝ)
    (hg : ∀ d ∈ n.divisors, 1 < d →
      |g d| ≤ C * (n:ℝ)^(1/2:ℝ) * (n:ℝ)^(-1/(2*(d:ℝ))) * f^(-(1-1/(d:ℝ)))) :
    |∑ d ∈ n.divisors.filter (fun d => 1 < d), g d| ≤ 48*C*(n:ℝ)^(-5/4:ℝ) := by
  classical
  let S := n.divisors.filter (fun d => 1 < d)
  let A := S.filter (fun d => d < 4)
  let B := S.filter (fun d => ¬ d < 4)
  have hN : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hNp : (0:ℝ) < n := by linarith
  have HA : A.card ≤ 2 := by
    have H : A ⊆ ({2,3} : Finset ℕ) := by
      intro d hd
      have hh := Finset.mem_filter.mp hd
      have hk := (Finset.mem_filter.mp hh.1).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    simpa using Finset.card_le_card H
  have HB : (B.card:ℝ) ≤ 2*(n:ℝ)^(1/2:ℝ) := by
    refine le_trans ?_ (divisor_count_real n)
    have Hsub : B ⊆ n.divisors := by
      intro d hd
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
    exact_mod_cast Finset.card_le_card Hsub
  have H (d : ℕ) (hd : d ∈ S) :
      |g d| ≤ 12*C*(n:ℝ)^(if (d:ℝ) < 4 then (-5/4:ℝ) else -7/4) := by
    obtain ⟨hdD,hd1⟩ := Finset.mem_filter.mp hd
    refine (hg d hdD hd1).trans (offList_term_cases n f C d hN hC hf ?_)
    have hdE : d = 2 ∨ d = 3 ∨ 4 ≤ d := by omega
    exact_mod_cast hdE
  have HA' : (A.card:ℝ) ≤ 2 := by exact_mod_cast HA
  calc
    _ ≤ ∑ d ∈ S, |g d| := Finset.abs_sum_le_sum_abs _ _
    _ = (∑ d ∈ A, |g d|) + ∑ d ∈ B, |g d| :=
      (Finset.sum_filter_add_sum_filter_not S (fun d => d<4) (fun d => |g d|)).symm
    _ ≤ (A.card:ℝ)*(12*C*(n:ℝ)^(-5/4:ℝ)) +
        (B.card:ℝ)*(12*C*(n:ℝ)^(-7/4:ℝ)) := by
      apply add_le_add
      · rw [← nsmul_eq_mul,← Finset.sum_const]
        apply Finset.sum_le_sum
        intro d hd
        obtain ⟨hS,h4⟩ := Finset.mem_filter.mp hd
        simpa [show (d:ℝ)<4 by exact_mod_cast h4] using H d hS
      · rw [← nsmul_eq_mul,← Finset.sum_const]
        apply Finset.sum_le_sum
        intro d hd
        obtain ⟨hS,h4⟩ := Finset.mem_filter.mp hd
        simpa [show ¬ (d:ℝ)<4 by exact_mod_cast h4] using H d hS
    _ ≤ 2*(12*C*(n:ℝ)^(-5/4:ℝ)) +
        (2*(n:ℝ)^(1/2:ℝ))*(12*C*(n:ℝ)^(-7/4:ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_right HA' (by positivity))
        (mul_le_mul_of_nonneg_right HB (by positivity))
    _ = _ := by
      have HE : (n:ℝ)^(1/2:ℝ)*(n:ℝ)^(-7/4:ℝ) = (n:ℝ)^(-5/4:ℝ) := by
        rw [← rpow_add hNp]; norm_num
      linear_combination 24*C*HE

#print axioms offList_divisor_sum
end KiwiLean.Wave50_8
