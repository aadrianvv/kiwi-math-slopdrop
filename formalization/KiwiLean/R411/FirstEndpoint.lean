import KiwiLean.R411.EndpointDilation
import KiwiLean.R411.FirstTestRatio

/-! Conversion of the half-line integral estimate into an actual endpoint
test, with the normalization in (16) and (17) of the finite-order argument. -/
noncomputable section
namespace KiwiLean.R411
open Spline

def firstFactor (n k : ℕ) : ℝ :=
  let R := coeff n (k-1) / coeff n k
  let S := coeff n k / coeff n (k+1)
  1.44 * (1 / (1 + S / (2*R)) - 1/3)

def reference (n k : ℕ) : ℝ :=
  coeff n k * (sigma n ^ ((k:ℝ)/n)) / D n k

theorem reference_pos {n k : ℕ} (hk : k ≤ n) (hn : 0 < n) :
    0 < reference n k := by
  have hc := coeff_pos hk
  unfold reference sigma D
  positivity

theorem scaled_first_test {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    {g : ℝ → ℝ} (hd : ContDiff ℝ n g)
    (hf : ∀ t : ℝ, 0 ≤ t → |g t| ≤ 1/2)
    (hg : ∀ t : ℝ, 0 ≤ t → |iteratedDeriv n g t| ≤ 1/2)
    (he : firstFactor n k ≤ 2 * |iteratedDeriv k g 0| / coeff n k) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ reference n k * firstFactor n k ≤
      |iteratedDeriv k f 0| / D n k := by
  have hp : (0:ℝ) < 1/2 := by norm_num
  have hc := coeff_pos hk
  refine ⟨_,dilate_admissible hn hp hp hd hf hg,?_⟩
  rw [dilate_at_zero hk hp hp hd, ← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
  refine (mul_le_mul_of_nonneg_left he (reference_pos hk hn).le).trans_eq ?_
  unfold reference
  field_simp

#print axioms scaled_first_test
end KiwiLean.R411
