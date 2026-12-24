import KiwiLean.P5e.KAnchorPrefix
import KiwiLean.P5e.TubeDMarks

namespace KiwiLean.P5e.KBonus
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open RestartD TubeD _root_.KiwiLean.P5e.Squash
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {d : ℕ}

open Bonus Metric

variable {Q : Direction d} {p C₀ H M : ℝ} {μ : ℝ → Measure (Ambient d)}
    {C : Cone.Corridor Q.K Q.v p C₀ μ} {k : ℕ} {r : ℝ≥0} {x y : Path d}

abbrev exitTime (Q : Direction d) := enter Q.v Q.K

theorem unscale {v w : Ambient d} {u : VectorD d} {e : ℝ}
    (hr : 0 < r) (hz : location v r u ∈ closedBall w e) :
    ‖toEuclidean d u-v - √(r:ℝ) • w‖ ≤ √(r:ℝ)*e := by
  have hr' : 0 < (r:ℝ) := hr
  have hh := mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) (Real.sqrt_nonneg (r:ℝ))
  rw [dist_eq_norm,← Real.norm_of_nonneg (Real.sqrt_nonneg (r:ℝ))] at hh
  rw [← norm_smul,smul_sub,location,smul_inv_smul₀ (by positivity),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hh
  exact hh

theorem admitted_confined (hm : 32*M ≤ √(r:ℝ)*C.η)
    (hx : x ∈ admitted Q (exitTime Q) k H M) :
    confined (epoch (exitTime Q) (32*k)) r C.η x := by
  intro t ht
  rw [epoch_toNNReal hx.1] at ht
  exact (hx.2.2 t ht).trans hm

/-- Two pieces need not be consecutive. The first face and the interior
waypoint pay for the entry edge; the second face pays for the exit edge. -/
def Compatible (Q : Direction d) (H : ℝ) (y x : Path d) : Prop :=
  ∃ (s t : ℝ≥0) (n : ℕ), 4*H ≤ (n:ℝ) ∧ t ≤ (exitTime Q x).toNNReal ∧
    Anchored Q x s t n ∧
    (toEuclidean d (y (exitTime Q y).toNNReal)-Q.v) + (toEuclidean d (x s)-Q.v) ∈ Q.K ∧
    toEuclidean d (x (exitTime Q x).toNNReal)-toEuclidean d (x t)-Q.v ∈ Q.K

theorem compatible (C : Cone.Corridor Q.K Q.v p C₀ μ)
    (hr : 0 < r) (hd : C.D ≤ √(r:ℝ)) (hm : 32*M ≤ √(r:ℝ)*C.η) (hH : 0 < H)
    (hy : y ∈ landing Q.v Q.K r C.y C.η)
    (hx : x ∈ injected C r (admitted Q (exitTime Q) k H M)) :
    Compatible Q H y x := by
  let τ : Path d → ℝ≥0∞ := delay (stamp r) r
  let σ := epoch (exitTime Q) (32*k)
  let a := (τ x).toNNReal
  let b := (σ (fresh τ x)).toNNReal
  have h₁ : x ∈ reach τ Q.v Q.K r (closedBall C.z C.η) := hx.1.1
  have h₂ : fresh τ x ∈ admitted Q (exitTime Q) k H M := hx.1.2
  have hc := admitted_confined (C := C) hm h₂
  have he := reach_after (C := C) (σ := σ) Q.cone hr h₁ h₂.1 hc
  have hs : after τ σ x < exitTime Q x := he.1
  have hle : a+b ≤ (exitTime Q x).toNNReal := by
    have hu : (after τ σ x).toNNReal ≤ (exitTime Q x).toNNReal :=
      ENNReal.coe_le_coe.mp (by
        rw [ENNReal.coe_toNNReal (ne_top_of_lt hs),ENNReal.coe_toNNReal hx.2.1]
        exact hs.le)
    rw [after,ENNReal.toNNReal_add (ne_top_of_lt h₁.1) h₂.1] at hu
    exact hu
  have hh : 4*H ≤ (score Q (fresh τ x) 0 b : ℝ) := by
    unfold b σ
    rw [epoch_toNNReal h₂.1]
    exact h₂.2.1
  have ha : Anchored Q (fresh τ x) 0 b (score Q (fresh τ x) 0 b) := by
    rcases score_spec Q (fresh τ x) 0 b with hz|ha
    · rw [hz,Nat.cast_zero] at hh
      linarith
    exact ha
  have hi := ha.reindex (y := x) (φ := fun u => a+u)
    (fun _ _ hle => add_le_add le_rfl hle) (x a)
    (fun u _ _ => (sub_add_cancel (x (a+u)) (x a)).symm)
  rw [add_zero] at hi
  refine ⟨a,a+b,_,hh,hle,hi,?_,?_⟩
  · have hh₀ := inserted_location (s := 0) hr h₁ hc bot_le
    rw [add_zero] at hh₀
    have hh₁ := unscale hr hh₀
    rw [mul_left_comm] at hh₁
    exact (C.insert _ hd _ _ _ (unscale hr hx.2.2) (unscale hr hy.2) hh₁).2.1
  · have hh₁ := unscale hr (inserted_location hr h₁ hc le_rfl)
    rw [mul_left_comm] at hh₁
    have hq := (C.insert _ hd _ _ _ (unscale hr hx.2.2) (unscale hr hy.2) hh₁).2.2
    rw [sub_sub_sub_cancel_right] at hq
    exact hq

#print axioms compatible

end
end KiwiLean.P5e.KBonus
