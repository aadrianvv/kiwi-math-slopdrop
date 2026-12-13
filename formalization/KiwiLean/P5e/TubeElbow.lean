import KiwiLean.P5e.PlanarRotation
import Mathlib.Topology.MetricSpace.Lipschitz

namespace KiwiLean.P5e.Tube
open Metric Set KiwiLean.P5d Pieces
noncomputable section

def arm (t : ↥unitInterval) : ℝ := min (2 * (t : ℝ)) 1
def leg (t : ↥unitInterval) : ℝ := max (2 * (t : ℝ) - 1) 0

def elbow (z u v : Plane) (t : ↥unitInterval) : Plane :=
  arm t • (u-z) + leg t • (v-u)

theorem arm_sub (t s : ↥unitInterval) : |arm t - arm s| ≤ 2 * dist t s := by
  have h := abs_min_sub_min_le_max (2 * (t : ℝ)) 1 (2 * (s : ℝ)) 1
  simpa [arm, Subtype.dist_eq, Real.dist_eq, ← mul_sub, abs_mul] using h

theorem leg_sub (t s : ↥unitInterval) : |leg t - leg s| ≤ 2 * dist t s := by
  have h := abs_max_sub_max_le_max (2 * (t : ℝ) - 1) 0 (2 * (s : ℝ) - 1) 0
  simpa [leg, Subtype.dist_eq, Real.dist_eq, sub_sub_sub_cancel_right, ← mul_sub, abs_mul] using h

theorem elbow_curve (z u v : Plane) :
    elbow z u v 0 = 0 ∧ ∀ t s,
      ‖elbow z u v t - elbow z u v s‖ ≤ 2 * (‖u-z‖ + ‖v-u‖) * dist t s := by
  refine ⟨by simp [elbow, arm, leg], ?_⟩
  intro t s
  have he : elbow z u v t - elbow z u v s =
      (arm t - arm s) • (u-z) + (leg t - leg s) • (v-u) := by
    simp only [elbow, sub_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ (2 * dist t s) * ‖u-z‖ + (2 * dist t s) * ‖v-u‖ :=
      add_le_add (mul_le_mul_of_nonneg_right (arm_sub t s) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (leg_sub t s) (norm_nonneg _))
    _ = _ := by ring

theorem elbow_one (z u v : Plane) : z + elbow z u v 1 = v := by
  change z + (min (2 * (1:ℝ)) 1 • (u-z) + max (2 * (1:ℝ) - 1) 0 • (v-u)) = v
  norm_num

theorem elbow_first (z u v : Plane) (t : ↥unitInterval) (h : (t:ℝ) ≤ 1/2) :
    z + elbow z u v t = (1-2*(t:ℝ)) • z + (2*(t:ℝ)) • u := by
  have h' : 2*(t:ℝ) ≤ 1 := by linarith
  rw [elbow, arm, leg, min_eq_left h', max_eq_right (sub_nonpos.mpr h'), zero_smul, add_zero]
  simp only [sub_smul, smul_sub, one_smul]
  abel

theorem elbow_second (z u v : Plane) (t : ↥unitInterval) (h : 1/2 ≤ (t:ℝ)) :
    z + elbow z u v t = (2-2*(t:ℝ)) • u + (2*(t:ℝ)-1) • v := by
  have h' : (1:ℝ) ≤ 2*(t:ℝ) := by linarith
  rw [elbow, arm, leg, min_eq_right h', max_eq_left (sub_nonneg.mpr h'), one_smul]
  module

#print axioms elbow_curve
#print axioms elbow_first
#print axioms elbow_second
end
end KiwiLean.P5e.Tube
