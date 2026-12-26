import KiwiLean.S0003.WindowPairs
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Polynomial shell counts and exponential vacancy decorrelation
give a uniform bound on the local pair contribution. Shells start at
one, allowing coincident labels in the first shell. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Tail
open Real MeasureTheory

def shellCost (d : ℕ) (a : ℝ) := ∑' n : ℕ, (n:ℝ)^d * exp (-a*n)

lemma shell_nonneg (d : ℕ) (a : ℝ) : 0 ≤ shellCost d a :=
  tsum_nonneg fun _ => by positivity

variable {α : Type*}

theorem shell_sum {d : ℕ} {a D B : ℝ} (ha : 0 < a) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (s : Finset α) (level : α → ℕ) (p : α → ℝ)
    (count : ∀ n : ℕ, ((s.filter (fun j => level j = n)).card : ℝ) ≤ D * n^d)
    (bound : ∀ j ∈ s, p j ≤ B * exp (-a * level j)) :
    (∑ j ∈ s, p j) ≤ D * B * shellCost d a := by
  have row (n : ℕ) :
      (∑ j ∈ s with level j = n, p j) ≤ D * B * ((n:ℝ)^d * exp (-a*n)) := by
    have H (j) (hj : j ∈ s.filter (fun j => level j = n)) : p j ≤ B * exp (-a*n) := by
      obtain ⟨e,b⟩ := Finset.mem_filter.mp hj
      rw [← b]
      exact bound j e
    apply (Finset.sum_le_sum H).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (count n) (by positivity : 0 ≤ B * exp (-a*n))).trans
      (le_of_eq (by ring))
  have J := Finset.sum_le_sum (s := s.image level) (fun n _ => row n)
  rw [Finset.sum_fiberwise_of_maps_to (fun _ hj => Finset.mem_image_of_mem level hj),
    ← Finset.mul_sum] at J
  exact J.trans (mul_le_mul_of_nonneg_left (Summable.sum_le_tsum
    _ (fun _ _ => by positivity) (Real.summable_pow_mul_exp_neg_nat_mul d ha))
      (mul_nonneg hD hB))

end KiwiLean.S0003.Tail
