import KiwiLean.R199.DivisorVariance
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# R199: real signs and the Hall–Montgomery example

Only positive inputs are relevant for multiplication. The convention
at zero does not affect counts on the initial segment.
-/

namespace KiwiLean.R199

open Finset
open scoped Classical
noncomputable section

structure Sign where
  value : ℕ → ℝ
  unit : ∀ n : ℕ, value n = 1 ∨ value n = -1
  mul : ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → value (m*n) = value m * value n

namespace Sign

variable (h : Sign)

def negative (N : ℕ) := (segment N).filter fun n => h.value n = -1
def positive (N : ℕ) := (segment N).filter fun n => h.value n = 1
def negPrimes (N : ℕ) := (Nat.primesLE N).filter fun p => h.value p = -1
def mean (N : ℕ) : ℝ := (∑ n ∈ segment N, h.value n) / (N:ℝ)

theorem mem_negative {N n : ℕ} :
    n ∈ h.negative N ↔ n ∈ segment N ∧ h.value n = -1 := mem_filter

theorem mem_positive {N n : ℕ} :
    n ∈ h.positive N ↔ n ∈ segment N ∧ h.value n = 1 := mem_filter

theorem mem_negPrimes {N p : ℕ} :
    p ∈ h.negPrimes N ↔ p ∈ Nat.primesLE N ∧ h.value p = -1 := mem_filter

theorem one : h.value 1 = 1 := by
  have he := h.mul 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at he
  rcases h.unit 1 with hp|hn
  · exact hp
  · rw [hn] at he
    norm_num at he

theorem card_add (N : ℕ) : (h.positive N).card + (h.negative N).card = N := by
  have he : h.negative N = (segment N).filter fun n => ¬ h.value n = 1 := by
    refine filter_congr fun n _ => ?_
    rcases h.unit n with he|he <;> norm_num [he]
  rw [he,positive,card_filter_add_card_filter_not,card_segment]

theorem mean_eq (N : ℕ) : h.mean N =
    ((h.positive N).card - ((h.negative N).card : ℝ)) / N := by
  have hbit (n : ℕ) : h.value n =
      (if h.value n = 1 then (1:ℝ) else 0) - (if h.value n = -1 then (1:ℝ) else 0) := by
    rcases h.unit n with he|he <;> norm_num [he]
  unfold mean
  conv_lhs => arg 1; arg 2; ext n; rw [hbit n]
  rw [sum_sub_distrib,← sum_filter,← sum_filter,sum_const,sum_const]
  simp [negative,positive]

end Sign

/-- Minus the lower endpoint of the real spectrum in
Granville–Soundararajan, *The spectrum of multiplicative functions*. -/
def hallD : ℝ := 2 * Real.log (1 + Real.sqrt (Real.exp 1)) - 1 -
  4 * ∫ t : ℝ in (1:ℝ)..Real.sqrt (Real.exp 1), Real.log t / (t + 1)

def alpha : ℝ := (1 + hallD) / 2

def cutoff (N : ℕ) : ℝ := (N:ℝ)^((1+Real.sqrt (Real.exp 1))⁻¹)

def largePrimes (N : ℕ) := (Nat.primesLE N).filter fun p : ℕ => cutoff N < (p:ℝ)

def largeCount (N n : ℕ) : ℕ := ∑ p ∈ largePrimes N, n.factorization p

def extremizer (N : ℕ) := (segment N).filter fun n => largeCount N n = 1

/-- Completely multiplicative sign flipping the primes above the
Hall–Montgomery cutoff up to N. -/
def hallSign (N : ℕ) : Sign where
  value n := (-1 : ℝ) ^ largeCount N n
  unit n := by
    rcases Nat.even_or_odd (largeCount N n) with he|ho
    · exact Or.inl (he.neg_one_pow)
    · exact Or.inr (ho.neg_one_pow)
  mul m n hm hn := by
    simp only [largeCount,Nat.factorization_mul hm hn,Finsupp.add_apply,sum_add_distrib,pow_add]

theorem hallSign_negPrimes (N : ℕ) : (hallSign N).negPrimes N = largePrimes N := by
  ext p
  by_cases hp : p ∈ Nat.primesLE N
  · have hh := Nat.prime_of_mem_primesLE hp
    have hc : largeCount N p = if p ∈ largePrimes N then 1 else 0 := by
      simp only [largeCount,hh.factorization,Finsupp.single_apply,eq_comm (a := p)]
      rw [sum_ite_eq']
    rw [Sign.mem_negPrimes,and_iff_right hp]
    change (-1 : ℝ) ^ largeCount N p = -1 ↔ _
    by_cases h : p ∈ largePrimes N <;> norm_num [hc,h]
  · simp [Sign.mem_negPrimes,largePrimes,hp]

theorem extremizer_subset (N : ℕ) : extremizer N ⊆ segment N := filter_subset _ _

theorem extremizer_equalLength (N : ℕ) : EqualLength (extremizer N) := by
  have hc {S : Finset ℕ} (hS : S ⊆ extremizer N) :
      largeCount N (∏ n ∈ S, n) = S.card := by
    simp only [largeCount,product_exponents (hS.trans (extremizer_subset N))]
    rw [sum_comm]
    simpa [largeCount] using sum_const_nat (s := S) (f := largeCount N) (m := 1)
      fun n hn => (mem_filter.mp (hS hn)).2
  intro S hs T ht heq
  rw [← hc hs,← hc ht,heq]

end
end KiwiLean.R199
