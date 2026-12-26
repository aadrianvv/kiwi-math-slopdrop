import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A target-only test for detecting both square signs. Group the twisted term
by square fibres *before* estimating it by weighted Cauchy--Schwarz. The lower
bound for the ordinary term uses only the source norm, its value at one marked
class, and vanishing wherever the target is too negative. -/
namespace KiwiLean.S0047.TargetSquareFibers
open Finset
variable {ι : Type*} [DecidableEq ι]

def pair (s : Finset ι) (w : ι → ℕ) (f g : ι → ℤ) : ℤ :=
  ∑ i ∈ s, (w i : ℤ) * f i * g i

def norm (s : Finset ι) (w : ι → ℕ) (f : ι → ℤ) : ℤ :=
  ∑ i ∈ s, (w i : ℤ) * (f i)^2

/-- The factor on the right is multiplied by the size of its image class.
Consequently a certificate for this identity needs no rational arithmetic. -/
def Pushes (s : Finset ι) (w : ι → ℕ) (sq : ι → ι) (y b : ι → ℤ) : Prop :=
  ∀ j ∈ s, (w j : ℤ) * b j =
    ∑ i ∈ s, if sq i = j then (w i : ℤ) * y i else 0

theorem regroup {s : Finset ι} {w : ι → ℕ} {sq : ι → ι} {y b : ι → ℤ}
    (inside : ∀ i ∈ s, sq i ∈ s) (h : Pushes s w sq y b) (x : ι → ℤ) :
    pair s w (x ∘ sq) y = pair s w x b := by
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, if sq i = j then x j * ((w i : ℤ) * y i) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Function.comp_apply, Finset.sum_ite_eq, inside i hi, ite_true]
      ring
    _ = ∑ j ∈ s, ∑ i ∈ s, if sq i = j then x j * ((w i : ℤ) * y i) else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      calc
        _ = ∑ i ∈ s, x j * (if sq i = j then (w i : ℤ) * y i else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases q : sq i = j <;> simp [q]
        _ = x j * ((w j : ℤ) * b j) := by rw [← Finset.mul_sum, ← h j hj]
        _ = _ := by ring

omit [DecidableEq ι] in
theorem cs {s : Finset ι} {w : ι → ℕ} {x b : ι → ℤ} :
    (pair s w x b)^2 ≤ norm s w x * norm s w b := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro j _; positivity
  · intro j _; positivity
  · intro j _; exact le_of_eq (by ring)

def floor (s : Finset ι) (w : ι → ℕ) (x y : ι → ℤ) (e : ι) (L : ℤ) : ℤ :=
  (w e : ℤ) * (x e)^2 * (y e - L) + L * norm s w x

theorem ordinary_floor {s : Finset ι} {w : ι → ℕ} {x y : ι → ℤ} {e : ι} {L : ℤ}
    (he : e ∈ s) (hl : ∀ i ∈ s, i ≠ e → x i = 0 ∨ L ≤ y i) :
    floor s w x y e L ≤ pair s w (fun i => (x i)^2) y := by
  calc
    _ = ∑ i ∈ s, ((if e = i then (w i : ℤ) * (x i)^2 * (y i - L) else 0) +
        L * ((w i : ℤ) * (x i)^2)) := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ← Finset.mul_sum]
      simp only [he, ite_true]
      rfl
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases ie : i = e
      · subst i
        simp only [ite_true]
        exact le_of_eq (by ring)
      · simp only [Ne.symm ie, ite_false, zero_add]
        rcases hl i hi ie with z | z
        · simp [z]
        · have u : 0 ≤ (w i : ℤ) * (x i)^2 := by positivity
          calc
            _ = ((w i : ℤ) * (x i)^2) * L := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left z u

/-- If the ordinary lower bound beats the target's normalized square-fibre
energy, the two signed correlations are both positive. -/
theorem both_signs {s : Finset ι} {w : ι → ℕ} {sq : ι → ι} {x y b : ι → ℤ}
    {e : ι} {L : ℤ} (he : e ∈ s)
    (hl : ∀ i ∈ s, i ≠ e → x i = 0 ∨ L ≤ y i)
    (inside : ∀ i ∈ s, sq i ∈ s) (push : Pushes s w sq y b)
    (hp : 0 < floor s w x y e L)
    (gap : norm s w x * norm s w b < (floor s w x y e L)^2) :
    0 < pair s w (fun i => (x i)^2) y + pair s w (x ∘ sq) y ∧
    0 < pair s w (fun i => (x i)^2) y - pair s w (x ∘ sq) y := by
  have hc : (pair s w (x ∘ sq) y)^2 < (floor s w x y e L)^2 := by
    rw [regroup inside push x]
    exact lt_of_le_of_lt cs gap
  have hf := ordinary_floor (w := w) he hl
  have a : -(floor s w x y e L) < pair s w (x ∘ sq) y := by
    by_contra! g
    have q := pow_le_pow_left₀ hp.le (show floor s w x y e L ≤ -pair s w (x ∘ sq) y by omega) 2
    nlinarith
  have c : pair s w (x ∘ sq) y < floor s w x y e L := by
    by_contra! g
    exact (not_lt_of_ge (pow_le_pow_left₀ hp.le g 2)) hc
  omega

#print axioms both_signs
end KiwiLean.S0047.TargetSquareFibers
