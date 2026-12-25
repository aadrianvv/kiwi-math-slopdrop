import KiwiLean.R404.RingCoreRadii
/-! # Radius-only constants for the normalized charts -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Real
open scoped NNReal
def mid (r : ℝ) := (r+1)/2

def chartLip {r : ℝ} (hr : r<1) : ℝ≥0 := ⟨2*coreBound (mid r)/(mid r-r), by
  have p : 0 < 1-mid r := by unfold mid; linarith
  have q : 0 < mid r-r := by unfold mid; linarith
  exact div_nonneg (mul_nonneg (by norm_num)
    (mul_nonneg (by norm_num) (Real.rpow_nonneg p.le _))) q.le⟩


theorem lt_mid {r : ℝ} (h : r<1) : r < mid r := by unfold mid; linarith
theorem mid_lt_one {r : ℝ} (h : r<1) : mid r < 1 := by unfold mid; linarith
theorem depth_pos {r : ℝ} (h : r<1) : 0 < coreDepth r :=
  div_pos (Real.rpow_pos_of_pos (sub_pos.mpr h) _) (by norm_num)

end KiwiLean.R404.RingTransfer
