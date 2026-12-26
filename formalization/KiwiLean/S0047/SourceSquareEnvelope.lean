import KiwiLean.S0047.TargetSquareFibers

/-! A source-wide signed-square certificate, complementary to grouping by the target.
Its ordinary omitted-class budget and twisted norm can be reused across many
different targets of the same degree. -/
namespace KiwiLean.S0047.TargetSquareFibers
open Finset
variable {ι : Type*} [DecidableEq ι]

def lowerBudget (s t : Finset ι) (w : ι → ℕ) (x y D : ι → ℤ) : ℤ :=
  pair t w (fun i => (x i)^2) y - pair (s \ t) w (fun i => (x i)^2) D

theorem ordinary_envelope {s t : Finset ι} {w : ι → ℕ} {x y D : ι → ℤ}
    (ht : t ⊆ s) (hd : ∀ i ∈ s \ t, x i = 0 ∨ -(D i) ≤ y i) :
    lowerBudget s t w x y D ≤ pair s w (fun i => (x i)^2) y := by
  have join : pair (s \ t) w (fun i => (x i)^2) y + pair t w (fun i => (x i)^2) y =
      pair s w (fun i => (x i)^2) y := Finset.sum_sdiff ht
  have tail : -pair (s \ t) w (fun i => (x i)^2) D ≤ pair (s \ t) w (fun i => (x i)^2) y := by
    unfold pair
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rcases hd i hi with z | lower
    · simp [z]
    · have hp : 0 ≤ (w i : ℤ) * (x i)^2 := by positivity
      simpa only [mul_neg] using (mul_le_mul_of_nonneg_left lower hp)
  unfold lowerBudget
  omega

/-- No stored target values off the cut are required: a pointwise column
bound and the *total* target row norm suffice. No square-root rounding enters
this statement; a trial certificate is rejected whenever the strict gap fails. -/
theorem source_envelope_both {s t : Finset ι} {w : ι → ℕ} {sq : ι → ι} {x y D : ι → ℤ}
    (ht : t ⊆ s) (hd : ∀ i ∈ s \ t, x i = 0 ∨ -(D i) ≤ y i)
    (hp : 0 < lowerBudget s t w x y D)
    (gap : norm s w (x ∘ sq) * norm s w y < (lowerBudget s t w x y D)^2) :
    0 < pair s w (fun i => (x i)^2) y + pair s w (x ∘ sq) y ∧
    0 < pair s w (fun i => (x i)^2) y - pair s w (x ∘ sq) y := by
  have hc : (pair s w (x ∘ sq) y)^2 < (lowerBudget s t w x y D)^2 :=
    lt_of_le_of_lt cs gap
  have hf := ordinary_envelope (w := w) ht hd
  have a : -(lowerBudget s t w x y D) < pair s w (x ∘ sq) y := by
    by_contra! h
    have q := pow_le_pow_left₀ hp.le (show lowerBudget s t w x y D ≤ -pair s w (x ∘ sq) y by omega) 2
    nlinarith
  have c : pair s w (x ∘ sq) y < lowerBudget s t w x y D := by
    by_contra! h
    exact (not_lt_of_ge (pow_le_pow_left₀ hp.le h 2)) hc
  omega

#print axioms source_envelope_both
end KiwiLean.S0047.TargetSquareFibers
