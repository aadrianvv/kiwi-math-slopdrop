import KiwiLean.S0047.TargetSquareFibers

/-! The retained classes need not be the identity, the largest classes, nor
all classes of a specified support size. This form therefore permits a target
to choose exactly those few source character values needed to beat the target's
square-fibre bill. -/
namespace KiwiLean.S0047.TargetSquareFibers
open Finset
variable {ι : Type*} [DecidableEq ι]

def cutFloor (s t : Finset ι) (w : ι → ℕ) (x y : ι → ℤ) (L : ℤ) : ℤ :=
  pair t w (fun i => (x i)^2) y + L * (norm s w x - norm t w x)

theorem ordinary_cut_floor {s t : Finset ι} {w : ι → ℕ} {x y : ι → ℤ} {L : ℤ}
    (ht : t ⊆ s) (hl : ∀ i ∈ s \ t, x i = 0 ∨ L ≤ y i) :
    cutFloor s t w x y L ≤ pair s w (fun i => (x i)^2) y := by
  have nr : norm (s \ t) w x + norm t w x = norm s w x := Finset.sum_sdiff ht
  have cr : pair (s \ t) w (fun i => (x i)^2) y + pair t w (fun i => (x i)^2) y =
      pair s w (fun i => (x i)^2) y := Finset.sum_sdiff ht
  have least : L * norm (s \ t) w x ≤ pair (s \ t) w (fun i => (x i)^2) y := by
    unfold norm pair
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rcases hl i hi with vanish | lower
    · simp [vanish]
    · have hp : 0 ≤ (w i : ℤ) * (x i)^2 := by positivity
      exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left lower hp)
  unfold cutFloor
  rw [← nr, add_sub_cancel_right, ← cr]
  omega

theorem selective_both {s t : Finset ι} {w : ι → ℕ} {sq : ι → ι} {x y b : ι → ℤ}
    {L : ℤ} (ht : t ⊆ s) (hl : ∀ i ∈ s \ t, x i = 0 ∨ L ≤ y i)
    (inside : ∀ i ∈ s, sq i ∈ s) (push : Pushes s w sq y b)
    (hp : 0 < cutFloor s t w x y L)
    (gap : norm s w x * norm s w b < (cutFloor s t w x y L)^2) :
    0 < pair s w (fun i => (x i)^2) y + pair s w (x ∘ sq) y ∧
    0 < pair s w (fun i => (x i)^2) y - pair s w (x ∘ sq) y := by
  have hc : (pair s w (x ∘ sq) y)^2 < (cutFloor s t w x y L)^2 := by
    rw [regroup inside push x]
    exact lt_of_le_of_lt cs gap
  have hf := ordinary_cut_floor (w := w) ht hl
  have a : -(cutFloor s t w x y L) < pair s w (x ∘ sq) y := by
    by_contra! h
    have q := pow_le_pow_left₀ hp.le (show cutFloor s t w x y L ≤ -pair s w (x ∘ sq) y by omega) 2
    nlinarith
  have c : pair s w (x ∘ sq) y < cutFloor s t w x y L := by
    by_contra! h
    exact (not_lt_of_ge (pow_le_pow_left₀ hp.le h 2)) hc
  omega

#print axioms selective_both
end KiwiLean.S0047.TargetSquareFibers
