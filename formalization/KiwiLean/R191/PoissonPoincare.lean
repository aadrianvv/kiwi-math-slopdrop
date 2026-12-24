module

public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# R191 §5: a finite-cutoff Poisson Poincaré inequality

Rather than centering at the integer part of the mean and comparing two
tails, we use the exact weight recursion. The cumulative energy
`Q n = ∑_{i<n} G i` majorizes squared increments of `g`:
`(g j - g i)^2 ≤ (j-i) (Q j-Q i)`. After symmetrizing this is a covariance
with the counting variable. Discrete summation by parts gives the desired
bound, with the boundary term at a finite cutoff of the good sign.
-/

@[expose] public section

open ProbabilityTheory Finset
open scoped NNReal

noncomputable section

namespace KiwiLean.R191

/-- The probability of exactly n points at intensity r. -/
def poissonWeight (r : ℝ≥0) (n : ℕ) : ℝ :=
  Real.exp (-r) * (r:ℝ)^n / n.factorial

theorem poissonWeight_nonneg (r : ℝ≥0) (n : ℕ) : 0 ≤ poissonWeight r n := by
  unfold poissonWeight
  positivity

theorem poissonWeight_mass (r : ℝ≥0) : HasSum (poissonWeight r) 1 :=
  hasSum_one_poissonMeasure r

theorem poissonWeight_partial_le (r : ℝ≥0) (s : Finset ℕ) :
    ∑ i ∈ s, poissonWeight r i ≤ 1 :=
  ((poissonWeight_mass r).summable.sum_le_tsum s
    (fun i _ => poissonWeight_nonneg r i)).trans_eq (poissonWeight_mass r).tsum_eq

theorem poissonWeight_succ (r : ℝ≥0) (n : ℕ) :
    poissonWeight r (n+1) * ((n:ℝ)+1) = r * poissonWeight r n := by
  unfold poissonWeight
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have h : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  field_simp

private theorem increments_le (g G : ℕ → ℝ)
    (h : ∀ i, (g (i+1)-g i)^2 ≤ G i) {i j : ℕ} (hij : i ≤ j) :
    (g j-g i)^2 ≤ ((j:ℝ)-i) * ((∑ k ∈ range j, G k) - ∑ k ∈ range i, G k) := by
  have hc := sum_mul_sq_le_sq_mul_sq (Ico i j) (fun _ => (1:ℝ))
    (fun k => g (k+1)-g k)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico, Nat.cast_sub hij,
    sum_Ico_sub g hij] at hc
  rw [← sum_Ico_eq_sub G hij]
  exact hc.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => h k)
    (sub_nonneg.mpr (Nat.cast_le.mpr hij)))

/-- An elementary symmetrization valid even for unnormalized weights. -/
private theorem spread_le_covariance (s : Finset ℕ) (p g Q : ℕ → ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (h : ∀ i j, (g i-g j)^2 ≤ ((i:ℝ)-j) * (Q i-Q j)) :
    (∑ i ∈ s, p i) * (∑ i ∈ s, p i * g i ^ 2) - (∑ i ∈ s, p i * g i)^2 ≤
      (∑ i ∈ s, p i) * (∑ i ∈ s, p i * i * Q i) -
      (∑ i ∈ s, p i * i) * (∑ i ∈ s, p i * Q i) := by
  suffices (∑ i ∈ s, p i) * (∑ i ∈ s, p i * g i ^ 2) +
      (∑ i ∈ s, p i * g i ^ 2) * (∑ i ∈ s, p i) -
      2 * ((∑ i ∈ s, p i * g i) * (∑ i ∈ s, p i * g i)) ≤
      (∑ i ∈ s, p i) * (∑ i ∈ s, p i * i * Q i) +
      (∑ i ∈ s, p i * i * Q i) * (∑ i ∈ s, p i) -
      (∑ i ∈ s, p i * i) * (∑ i ∈ s, p i * Q i) -
      (∑ i ∈ s, p i * Q i) * (∑ i ∈ s, p i * i) by linarith
  simp only [sum_mul_sum]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (hp i) (hp j))]

/-- At every truncation, a Poisson-weighted discrete covariance is bounded
by the mean times the sum of the energies up to the preceding index. -/
theorem poisson_poincare_finite (r : ℝ≥0) (g G : ℕ → ℝ)
    (h : ∀ i, (g (i+1)-g i)^2 ≤ G i) (N : ℕ) :
    (∑ i ∈ range (N+1), poissonWeight r i) *
      (∑ i ∈ range (N+1), poissonWeight r i * g i ^ 2) -
      (∑ i ∈ range (N+1), poissonWeight r i * g i)^2 ≤
      r * ∑ i ∈ range N, poissonWeight r i * G i := by
  let p := poissonWeight r
  let Q (n : ℕ) := ∑ k ∈ range n, G k
  let s := range (N+1)
  have hp := poissonWeight_nonneg r
  have hG (i : ℕ) := (sq_nonneg _).trans (h i)
  have hQ (i j : ℕ) : (g i - g j)^2 ≤ ((i:ℝ)-j) * (Q i-Q j) := by
    rcases le_total j i with he|he
    · exact increments_le g G h he
    · rw [show (g i-g j)^2 = (g j-g i)^2 by ring, ← neg_sub (j:ℝ) i, ← neg_sub (Q j) (Q i), neg_mul_neg]
      exact increments_le g G h he
  refine (spread_le_covariance s p g Q hp hQ).trans ?_
  have h₁ : ∑ i ∈ s, p i * i = (r:ℝ) * ((∑ i ∈ s, p i) - p N) := by
    unfold s p
    rw [sum_range_succ', sum_range_succ, add_sub_cancel_right]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero,
      poissonWeight_succ, ← Finset.mul_sum]
  have h₂ : ∑ i ∈ s, p i * i * Q i =
      (r:ℝ) * ((∑ i ∈ s, p i * Q i) - p N * Q N + ∑ i ∈ range N, p i * G i) := by
    have hstep (i : ℕ) : Q (i+1) = Q i + G i := sum_range_succ G _
    unfold s p
    rw [sum_range_succ', sum_range_succ, add_sub_cancel_right]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, zero_mul, add_zero,
      poissonWeight_succ, hstep]
    simp only [mul_assoc, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have h₃ : (∑ i ∈ s, p i * Q i) ≤ (∑ i ∈ s, p i) * Q N := by
    rw [Finset.sum_mul]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hp i)
    have hi' : i ≤ N := Nat.le_of_lt_succ (mem_range.mp hi)
    exact sum_le_sum_of_subset_of_nonneg (range_mono hi') (fun j _ _ => hG j)
  have h₄ : 0 ≤ ∑ i ∈ range N, p i * G i :=
    sum_nonneg fun i _ => mul_nonneg (hp i) (hG i)
  rw [h₂,h₁]
  change _ ≤ (r:ℝ) * ∑ i ∈ range N, p i * G i
  have h₅ : ∑ i ∈ s, p i ≤ 1 := poissonWeight_partial_le r s
  have h₆ : 0 ≤ p N := hp N
  linarith only [mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (r:ℝ) * p N),
    mul_le_mul_of_nonneg_right h₅ (mul_nonneg r.coe_nonneg h₄)]



private theorem poisson_conditional_bound (r : ℝ≥0) (g S G : ℕ → ℝ)
    (h₀ : S 0 ≤ g 0 ^ 2)
    (hs : ∀ i, S (i+1) - g (i+1) ^ 2 ≤ ((i:ℝ)+1) * G i) (N : ℕ) :
    (∑ i ∈ range (N+1), poissonWeight r i * S i) ≤
      (∑ i ∈ range (N+1), poissonWeight r i * g i ^ 2) +
      (r:ℝ) * ∑ i ∈ range N, poissonWeight r i * G i := by
  rw [← sub_le_iff_le_add', ← Finset.sum_sub_distrib, sum_range_succ', Finset.mul_sum]
  refine add_le_of_le_of_nonpos ?_ (sub_nonpos.mpr
    (mul_le_mul_of_nonneg_left h₀ (poissonWeight_nonneg _ _)))
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sub]
  exact (mul_le_mul_of_nonneg_left (hs i) (poissonWeight_nonneg _ _)).trans_eq (by
    rw [← mul_assoc, poissonWeight_succ, mul_assoc])

/-- A finite mixture variance bound: the two contributions are variation
of the conditional means and variation within a fixed sample size. -/
theorem poisson_mixture_finite (r : ℝ≥0) (g S G : ℕ → ℝ)
    (h : ∀ i, (g (i+1)-g i)^2 ≤ G i) (h₀ : S 0 ≤ g 0 ^ 2)
    (hs : ∀ i, S (i+1) - g (i+1) ^ 2 ≤ ((i:ℝ)+1) * G i) (N : ℕ) :
    (∑ i ∈ range (N+1), poissonWeight r i) *
      (∑ i ∈ range (N+1), poissonWeight r i * S i) -
      (∑ i ∈ range (N+1), poissonWeight r i * g i)^2 ≤
      2 * r * ∑ i ∈ range N, poissonWeight r i * G i := by
  have hh := poisson_conditional_bound r g S G h₀ hs N
  have ha := mul_le_mul_of_nonneg_left hh
    (sum_nonneg (s := range (N+1)) (fun i _ => poissonWeight_nonneg r i))
  have hz : 0 ≤ (r:ℝ) * ∑ i ∈ range N, poissonWeight r i * G i :=
    mul_nonneg r.coe_nonneg (sum_nonneg fun i _ =>
      mul_nonneg (poissonWeight_nonneg r i) ((sq_nonneg _).trans (h i)))
  linarith only [ha, poisson_poincare_finite r g G h N,
    mul_le_mul_of_nonneg_right (poissonWeight_partial_le r (range (N+1))) hz]

end KiwiLean.R191
