import KiwiLean.S0047.TargetSquareFibers
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Cancel just one image fibre in a twisted character sum, without building
a complete adjoint square table. All remaining classes can be bounded termwise. -/
namespace KiwiLean.S0047.TargetSquareFibers
open Finset
variable {ι : Type*} [DecidableEq ι]

def oneCharge (s : Finset ι) (w : ι → ℕ) (sq : ι → ι) (x y D : ι → ℤ) (e : ι) : ℤ :=
  let seen := s.filter (fun i => sq i = e)
  |x e| * |∑ i ∈ seen, (w i : ℤ) * y i| +
  ∑ i ∈ s \ seen, (w i : ℤ) * |y i| * D (sq i)

theorem one_charge_bounds {s : Finset ι} {w : ι → ℕ} {sq : ι → ι}
    {x y D : ι → ℤ} {e : ι} (bound : ∀ i ∈ s, sq i ≠ e → |x (sq i)| ≤ D (sq i)) :
    |pair s w (x ∘ sq) y| ≤ oneCharge s w sq x y D e := by
  let seen := s.filter (fun i => sq i = e)
  have incl : seen ⊆ s := Finset.filter_subset _ _
  have split : pair (s \ seen) w (x ∘ sq) y + pair seen w (x ∘ sq) y = pair s w (x ∘ sq) y :=
    Finset.sum_sdiff incl
  have fibre : pair seen w (x ∘ sq) y = x e * (∑ i ∈ seen, (w i : ℤ) * y i) := by
    unfold pair
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have H := (Finset.mem_filter.mp (show i ∈ s.filter (fun i => sq i = e) from hi)).2
    rw [Function.comp_apply, H]
    ring
  have remain : |pair (s \ seen) w (x ∘ sq) y| ≤
      ∑ i ∈ s \ seen, (w i : ℤ) * |y i| * D (sq i) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨his, hin⟩ := Finset.mem_sdiff.mp hi
    have hne : sq i ≠ e := fun eq => hin (Finset.mem_filter.mpr ⟨his, eq⟩)
    have h := mul_le_mul_of_nonneg_left (bound i his hne) (show 0 ≤ (w i : ℤ) * |y i| by positivity)
    simpa only [abs_mul, abs_of_nonneg (show 0 ≤ (w i : ℤ) by exact_mod_cast Nat.zero_le _), Function.comp_apply, mul_assoc, mul_comm, mul_left_comm] using h
  rw [← split]
  apply (abs_add_le _ _).trans
  rw [fibre, abs_mul]
  change _ ≤ |x e| * |∑ i ∈ seen, (w i : ℤ) * y i| + ∑ i ∈ s \ seen, (w i : ℤ) * |y i| * D (sq i)
  omega

theorem one_fibre_both {s : Finset ι} {w : ι → ℕ} {sq : ι → ι}
    {x y D : ι → ℤ} {e : ι} {L : ℤ} (he : e ∈ s)
    (low : ∀ i ∈ s, i ≠ e → x i = 0 ∨ L ≤ y i)
    (bound : ∀ i ∈ s, sq i ≠ e → |x (sq i)| ≤ D (sq i))
    (gap : oneCharge s w sq x y D e < floor s w x y e L) :
    0 < pair s w (fun i => (x i)^2) y + pair s w (x ∘ sq) y ∧
    0 < pair s w (fun i => (x i)^2) y - pair s w (x ∘ sq) y := by
  have h := one_charge_bounds (y := y) (w := w) bound
  have c := ordinary_floor (w := w) he low
  have neg := neg_abs_le (pair s w (x ∘ sq) y)
  have pos := le_abs_self (pair s w (x ∘ sq) y)
  omega

#print axioms one_fibre_both
end KiwiLean.S0047.TargetSquareFibers
