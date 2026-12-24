
import KiwiLean.R404.GridDifferences
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul


/-! R404 §5: the scaled line on each mesh cell. Adjacent cells agree at
their shared endpoint and the slope is exactly the next scaled
difference evaluated at the left grid point. -/

namespace KiwiLean.R404

noncomputable def gridCell (M C : ℝ) (j : ℕ) (q : ℕ → ℝ) (k : ℕ) (v : ℝ) : ℝ :=
  scaled M C j q k + (M * v - k) * (scaled M C j q (k+1) - scaled M C j q k)

theorem gridCell_left {M C : ℝ} (hM : M ≠ 0) (j k : ℕ) (q : ℕ → ℝ) :
    gridCell M C j q k ((k : ℝ) / M) = scaled M C j q k := by
  unfold gridCell
  have h : M * ((k : ℝ) / M) = (k : ℝ) := by field_simp
  rw [h, sub_self, zero_mul, add_zero]

theorem gridCell_right {M C : ℝ} (hM : M ≠ 0) (j k : ℕ) (q : ℕ → ℝ) :
    gridCell M C j q k (((k+1 : ℕ) : ℝ) / M) = scaled M C j q (k+1) := by
  unfold gridCell
  have h : M * (((k+1 : ℕ) : ℝ) / M) = ((k+1 : ℕ) : ℝ) := by field_simp
  rw [h, Nat.cast_succ]
  ring

theorem gridCell_join {M C : ℝ} (hM : M ≠ 0) (j k : ℕ) (q : ℕ → ℝ) :
    gridCell M C j q k (((k+1 : ℕ) : ℝ) / M) =
      gridCell M C j q (k+1) (((k+1 : ℕ) : ℝ) / M) :=
  (gridCell_right hM j k q).trans (gridCell_left hM j (k+1) q).symm

theorem gridCell_hasDerivAt {M C : ℝ} (hM : M ≠ 0) (j k : ℕ)
    (q : ℕ → ℝ) (v : ℝ) :
    HasDerivAt (gridCell M C j q k) (scaled M C (j+1) q k) v := by
  have h := ((((hasDerivAt_id' (x := v)).const_mul M).sub_const (k : ℝ)).mul_const
    (scaled M C j q (k+1) - scaled M C j q k)).const_add (scaled M C j q k)
  have slope : M * 1 * (scaled M C j q (k+1) - scaled M C j q k) =
      scaled M C (j+1) q k := by
    rw [mul_one, scaled_sub_eq hM]
    field_simp
  unfold gridCell
  rw [← slope]
  exact h

#print axioms gridCell_join
#print axioms gridCell_hasDerivAt

end KiwiLean.R404
