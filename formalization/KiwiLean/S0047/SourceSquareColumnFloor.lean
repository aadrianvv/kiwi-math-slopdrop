import KiwiLean.S0047.SourceSquareEnvelope
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Order.Group.Unbundled.Int

/-! A local column estimate obtained directly from the very same irreducible
row norm. In particular full column orthogonality or completeness of a list
of irreducibles is not needed to apply the square-envelope certificate. -/
namespace KiwiLean.S0047.TargetSquareFibers
open Finset
variable {ι : Type*}

theorem row_entry_abs {s : Finset ι} {w : ι → ℕ} {y : ι → ℤ}
    {r : ι} {N z : ℕ} (hr : r ∈ s) (hw : 0 < w r) (hz : w r * z = N)
    (hy : norm s w y = (N : ℤ)) : |y r| ≤ (Nat.sqrt z : ℤ) := by
  have slice : (w r : ℤ) * (y r)^2 ≤ norm s w y :=
    Finset.single_le_sum (f := fun i => (w i : ℤ) * (y i)^2) (fun i _ => by positivity) hr
  rw [hy, ← hz, Nat.cast_mul] at slice
  have bound : (y r)^2 ≤ (z : ℤ) := by
    by_contra! h
    exact (not_lt_of_ge slice) (mul_lt_mul_of_pos_left h (by exact_mod_cast hw))
  have p : ((y r).natAbs : ℤ) * ((y r).natAbs : ℤ) ≤ (z : ℤ) := by
    simpa only [Int.natCast_natAbs, ← sq, sq_abs] using bound
  have n : (y r).natAbs ≤ Nat.sqrt z := Nat.le_sqrt.mpr (by exact_mod_cast p)
  simpa only [Int.natCast_natAbs] using (show ((y r).natAbs : ℤ) ≤ (Nat.sqrt z : ℤ) by exact_mod_cast n)

theorem exact_source_envelope {s t : Finset ι} [DecidableEq ι] {w z : ι → ℕ}
    {sq : ι → ι} {x y : ι → ℤ} {N : ℕ} (ht : t ⊆ s)
    (prices : ∀ i ∈ s, 0 < w i ∧ w i * z i = N) (row : norm s w y = (N : ℤ))
    (hp : 0 < lowerBudget s t w x y (fun i => (Nat.sqrt (z i) : ℤ)))
    (gap : norm s w (x ∘ sq) * (N : ℤ) <
      (lowerBudget s t w x y (fun i => (Nat.sqrt (z i) : ℤ)))^2) :
    0 < pair s w (fun i => (x i)^2) y + pair s w (x ∘ sq) y ∧
    0 < pair s w (fun i => (x i)^2) y - pair s w (x ∘ sq) y := by
  apply source_envelope_both ht _ hp (by simpa only [row] using gap)
  intro i hi
  right
  have h := Finset.mem_sdiff.mp hi
  have b := row_entry_abs h.1 (prices i h.1).1 (prices i h.1).2 row
  have c := neg_abs_le (y i)
  omega

#print axioms exact_source_envelope
end KiwiLean.S0047.TargetSquareFibers
