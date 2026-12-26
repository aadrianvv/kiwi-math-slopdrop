import KiwiLean.S0003.ShellBound

/-! Sum the two-site estimate over a full outer neighborhood.
The short range uses only the ball count, including coincidences.
The outer annulus is summed using its cardinality and a uniform gain. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Tail
open Real MeasureTheory

variable {α : Type*}

theorem close_sum {d : ℕ} {a D B h u r R : ℝ} (ha : 0 < a) (hD : 0 ≤ D)
    (hB : 0 ≤ B) (hr : 0 < r) (hh : 0 < h) (step : r/2 ≤ u*h)
    (s : Finset α) (distance p : α → ℝ)
    (nn : ∀ j ∈ s, 0 ≤ distance j)
    (count : ∀ n : ℕ, 1 ≤ n → ((s.filter (fun j => distance j < n*h)).card : ℝ) ≤ D * n^d)
    (outer : (s.card : ℝ) * exp (-(a*u)) ≤ R)
    (bound : ∀ j ∈ s, p j ≤ B * exp (-(a*u*min (distance j/r) 1))) :
    (∑ j ∈ s, p j) ≤ (D * exp (a/2) * shellCost d (a/2) + R) * B := by
  classical
  let inner := s.filter (fun j => distance j ≤ r)
  let rest := s.filter (fun j => ¬distance j ≤ r)
  have short : (∑ j ∈ inner, p j) ≤ D * (B * exp (a/2)) * shellCost d (a/2) := by
    refine local_pair ha hD hB hr hh step inner distance p
      (fun j hj => nn j (Finset.mem_filter.mp hj).1) ?_ ?_
    · intro n hn
      refine le_trans ?_ (count n hn)
      apply Nat.cast_le.mpr
      refine Finset.card_le_card fun j hj => ?_
      obtain ⟨e,b⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp e).1,b⟩
    intro j hj
    obtain ⟨e,b⟩ := Finset.mem_filter.mp hj
    have H := bound j e
    rw [min_eq_left ((div_le_one hr).mpr b)] at H
    exact H
  have far (j) (hj : j ∈ rest) : p j ≤ B * exp (-(a*u)) := by
    obtain ⟨e,b⟩ := Finset.mem_filter.mp hj
    have H := bound j e
    rw [min_eq_right ((one_le_div hr).mpr (lt_of_not_ge b).le),mul_one] at H
    exact H
  have long : (∑ j ∈ rest, p j) ≤ R * B := by
    apply (Finset.sum_le_sum far).trans
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm B,← mul_assoc]
    have le : (rest.card:ℝ) ≤ s.card := Nat.cast_le.mpr
      (Finset.card_le_card (Finset.filter_subset _ _))
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right le (exp_pos _).le).trans outer) hB
  rw [← Finset.sum_filter_add_sum_filter_not s (fun j => distance j ≤ r)]
  exact (add_le_add short long).trans (le_of_eq (by ring))

end KiwiLean.S0003.Tail
