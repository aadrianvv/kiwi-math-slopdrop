import KiwiLean.S0003.ShellSum
import Mathlib.Algebra.Order.Floor.Ring

/-! Discretize the short-range exponential gain in (7). When u h/r
is bounded below, each shell gains a fixed exponential factor. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Tail
open Real MeasureTheory

def band (s h : ℝ) := ⌊s / h⌋₊ + 1

lemma band_lt {s h : ℝ} (hh : 0 < h) : s < (band s h : ℝ) * h := by
  rw [← div_lt_iff₀ hh]
  simp only [band,Nat.cast_add,Nat.cast_one]
  exact Nat.lt_floor_add_one _

lemma band_decay {s h u r a : ℝ} (hr : 0 < r) (hh : 0 < h) (hs : 0 ≤ s)
    (ha : 0 < a) (step : r/2 ≤ u*h) :
    exp (-(a*u*(s/r))) ≤ exp (a/2) * exp (-(a/2) * band s h) := by
  have B : (s/h) * r / 2 ≤ s*u := by
    have H := mul_le_mul_of_nonneg_left step (div_nonneg hs hh.le)
    rw [show s/h*(u*h) = s*u by field_simp] at H
    linarith
  have K : (band s h:ℝ) ≤ s/h + 1 := by
    simp only [band,Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.floor_le (div_nonneg hs hh.le)) le_rfl
  have H : ((band s h : ℝ) - 1)/2 ≤ s*u/r := by
    rw [le_div_iff₀ hr]
    nlinarith [mul_le_mul_of_nonneg_right K hr.le]
  rw [← exp_add,exp_le_exp]
  rw [show a*u*(s/r) = a*(s*u/r) by ring]
  linarith [mul_le_mul_of_nonneg_left H ha.le]

variable {α : Type*}

theorem local_pair {d : ℕ} {a D B h u r : ℝ} (ha : 0 < a) (hD : 0 ≤ D)
    (hB : 0 ≤ B) (hr : 0 < r) (hh : 0 < h) (step : r/2 ≤ u*h)
    (s : Finset α) (distance p : α → ℝ)
    (nn : ∀ j ∈ s, 0 ≤ distance j)
    (count : ∀ n : ℕ, 1 ≤ n → ((s.filter (fun j => distance j < n*h)).card : ℝ) ≤ D * n^d)
    (bound : ∀ j ∈ s, p j ≤ B * exp (-(a*u*(distance j/r)))) :
    (∑ j ∈ s, p j) ≤ D * (B * exp (a/2)) * shellCost d (a/2) := by
  classical
  refine shell_sum (by positivity) hD (by positivity) s (fun j => band (distance j) h) p ?_ ?_
  · intro n
    cases n with
    | zero =>
      simp only [band,Nat.succ_ne_zero,Finset.filter_false,Finset.card_empty,Nat.cast_zero]
      positivity
    | succ n =>
      apply le_trans _ (count (n+1) (by omega))
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro j hj
      obtain ⟨e,b⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_filter.mpr ⟨e,?_⟩
      rw [← b]
      exact band_lt hh
  intro j hj
  rw [mul_assoc]
  exact (bound j hj).trans (mul_le_mul_of_nonneg_left
    (band_decay hr hh (nn j hj) ha step) hB)

end KiwiLean.S0003.Tail
