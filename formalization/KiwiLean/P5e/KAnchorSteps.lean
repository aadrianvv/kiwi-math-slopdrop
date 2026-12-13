import KiwiLean.P5e.KAnchorPieces

namespace KiwiLean.P5e.KBonus
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open RestartD TubeD _root_.KiwiLean.P5e.Squash
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {d : ℕ}

open Bonus

def GoodSteps (Q : Direction d) (τ : Path d → ℝ≥0∞) (x : Path d) : Prop :=
  ∀ i, toEuclidean d (x (clock τ x (i+1)) - x (clock τ x i))-Q.v ∈ Q.K

theorem clock_mono (τ : Path d → ℝ≥0∞) (x : Path d) : Monotone (clock τ x) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [clock_succ]
  exact le_add_of_nonneg_right zero_le

variable {Q : Direction d} {τ : Path d → ℝ≥0∞} {x : Path d} {μ : Measure (Path d)}

theorem GoodSteps.path (h : GoodSteps Q τ x) (s k : ℕ) :
    Anchored Q x (clock τ x s) (clock τ x (s+k)) k := by
  induction k with
  | zero => exact Anchored.refl Q _ _
  | succ k ih =>
    exact ih.append (Anchored.single (clock_mono τ x (Nat.le_succ (s+k))) (h _))

theorem GoodSteps.base (h : GoodSteps Q τ x) (hx : x 0 = 0) (k : ℕ) :
    (k:ℝ) ≤ reward (parts τ) (anchoredPay Q k) 0 x := by
  rw [reward_score Q τ hx]
  exact Nat.cast_le.mpr (h.path 0 k).le_score

theorem GoodSteps.three (h : GoodSteps Q τ x) (hx : x 0 = 0) (k : ℕ) :
    reward (parts τ) (anchoredPay Q k) 0 x + reward (parts τ) (anchoredPay Q k) k x +
      reward (parts τ) (anchoredPay Q k) (2*k) x ≤
      reward (parts τ) (anchoredPay Q (3*k)) 0 x := by
  rw [reward_score Q τ hx,reward_score Q τ hx,reward_score Q τ hx,reward_score Q τ hx,
    zero_add,zero_add,show 2*k = k+k by omega,show 3*k = k+k+k by omega,
    ← Nat.cast_add,← Nat.cast_add,Nat.cast_le]
  have h₀ := (h.path 0 k).maximal
  rw [zero_add] at h₀
  exact ((h₀.append (h.path k k).maximal).append (h.path (k+k) k).maximal).le_score

theorem anchored_one (P : Pieces μ (parts τ)) (h : ∀ᵐ x ∂μ, x 0 = 0 ∧ GoodSteps Q τ x) :
    normalized μ (parts τ) (anchoredPay Q 1) 1 = 1 := by
  have : IsProbabilityMeasure μ := P.indep.isProbabilityMeasure
  have he : (∫ x, clipped (parts τ) (anchoredPay Q 1) 1 0 x ∂μ) = ∫ _ : Path d, (1:ℝ) ∂μ := by
    apply integral_congr_ae
    filter_upwards [h] with x hx
    exact min_eq_right (by simpa only [Nat.cast_one] using hx.2.base hx.1 1)
  unfold normalized meanClip
  rw [he,integral_const,probReal_univ,one_smul,div_one]

theorem normalized_score (Q : Direction d) (hs : ∀ᵐ x ∂μ, x 0 = 0) (τ : Path d → ℝ≥0∞) (k : ℕ) (H : ℝ) :
    normalized μ (parts τ) (anchoredPay Q k) H =
      (∫ x, min (score Q x 0 (clock τ x k) : ℝ) H ∂μ) / H := by
  unfold normalized meanClip clipped
  congr 1
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  rw [reward_score Q τ hx,clock_zero,zero_add]

#print axioms GoodSteps.three
#print axioms anchored_one

end
end KiwiLean.P5e.KBonus
