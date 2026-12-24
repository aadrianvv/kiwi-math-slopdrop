module

public import KiwiLean.S0689.PartialSums

@[expose] public section

namespace KiwiLean.S0689.Weighted

noncomputable section

def greedyRound (x : ℝ) : ℤ := ⌊x + 1 / 2⌋

theorem abs_sub_greedyRound_le (x : ℝ) : |x - (greedyRound x : ℝ)| ≤ 1 / 2 := by
  have hlo : (greedyRound x : ℝ) ≤ x + 1 / 2 := by
    exact Int.floor_le _
  have hhi : x + 1 / 2 < (greedyRound x : ℝ) + 1 := by
    exact Int.lt_floor_add_one _
  rw [abs_le]
  constructor <;> linarith

theorem abs_sub_greedyRound_mul_le {x p : ℝ} (hp : 0 < p) :
    |x - (greedyRound (x / p) : ℝ) * p| ≤ p / 2 := by
  have h := abs_sub_greedyRound_le (x / p)
  have heq : (x / p - (greedyRound (x / p) : ℝ)) * p =
      x - (greedyRound (x / p) : ℝ) * p := by
    field_simp
  calc
    |x - (greedyRound (x / p) : ℝ) * p| =
        |(x / p - (greedyRound (x / p) : ℝ)) * p| := by rw [heq]
    _ = |x / p - (greedyRound (x / p) : ℝ)| * |p| := abs_mul _ _
    _ = |x / p - (greedyRound (x / p) : ℝ)| * p := by rw [abs_of_pos hp]
    _ ≤ (1 / 2) * p := mul_le_mul_of_nonneg_right h hp.le
    _ = p / 2 := by ring

end

end KiwiLean.S0689.Weighted
