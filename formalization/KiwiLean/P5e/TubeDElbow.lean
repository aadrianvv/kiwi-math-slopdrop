import KiwiLean.P5e.TubeDEuclidean
import KiwiLean.P5e.TubeElbow

namespace KiwiLean.P5e.TubeD
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open RestartD Real
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {d : ℕ}

def elbow (z u v : Ambient d) (t : ↥unitInterval) : Ambient d :=
  Tube.arm t • (u-z) + Tube.leg t • (v-u)

theorem elbow_curve (z u v : Ambient d) :
    elbow z u v 0 = 0 ∧ ∀ t s,
      ‖elbow z u v t - elbow z u v s‖ ≤ 2 * (‖u-z‖ + ‖v-u‖) * dist t s := by
  refine ⟨by simp [elbow, Tube.arm, Tube.leg], ?_⟩
  intro t s
  have he : elbow z u v t - elbow z u v s =
      (Tube.arm t - Tube.arm s) • (u-z) + (Tube.leg t - Tube.leg s) • (v-u) := by
    simp only [elbow, sub_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ (2 * dist t s) * ‖u-z‖ + (2 * dist t s) * ‖v-u‖ :=
      add_le_add (mul_le_mul_of_nonneg_right (Tube.arm_sub t s) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (Tube.leg_sub t s) (norm_nonneg _))
    _ = _ := by ring

theorem elbow_one (z u v : Ambient d) : z + elbow z u v 1 = v := by
  change z + (min (2 * (1:ℝ)) 1 • (u-z) + max (2 * (1:ℝ) - 1) 0 • (v-u)) = v
  norm_num

theorem elbow_first (z u v : Ambient d) (t : ↥unitInterval) (h : (t:ℝ) ≤ 1/2) :
    z + elbow z u v t = (1-2*(t:ℝ)) • z + (2*(t:ℝ)) • u := by
  have h' : 2*(t:ℝ) ≤ 1 := by linarith
  rw [elbow, Tube.arm, Tube.leg, min_eq_left h', max_eq_right (sub_nonpos.mpr h'), zero_smul, add_zero]
  simp only [sub_smul, smul_sub, one_smul]
  abel

theorem elbow_second (z u v : Ambient d) (t : ↥unitInterval) (h : 1/2 ≤ (t:ℝ)) :
    z + elbow z u v t = (2-2*(t:ℝ)) • u + (2*(t:ℝ)-1) • v := by
  have h' : (1:ℝ) ≤ 2*(t:ℝ) := by linarith
  rw [elbow, Tube.arm, Tube.leg, min_eq_right h', max_eq_left (sub_nonneg.mpr h'), one_smul]
  module

theorem elbow_support {H : Set (Ambient d)} (hH : IsCompact H) (u v : Ambient d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0:ℝ), ∀ z ∈ H,
      c ≤ (standard d : Measure (Piece d)).real (course (elbow z u v) ε) := by
  obtain ⟨M,hM⟩ := hH.exists_bound_of_continuousOn
    (show ContinuousOn (fun z => u-z) H from (continuous_const.sub continuous_id).continuousOn)
  obtain ⟨c,hc,hm⟩ := euclidean_support d
    (show 0 ≤ 2*(|M|+‖v-u‖) by positivity) hε
  refine ⟨c,hc,fun z hz => hm _ (elbow_curve z u v).1 (fun t s => ?_)⟩
  have hh : ‖u-z‖ ≤ |M| := (hM z hz).trans (le_abs_self _)
  exact ((elbow_curve z u v).2 t s).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add hh le_rfl) (by norm_num)) dist_nonneg)

theorem elbow_continuous {g : VectorD d → Ambient d} (hg : Continuous g) (u v : Ambient d)
    (t : ↥unitInterval) : Continuous (fun x => elbow (g x) u v t) := by
  unfold elbow
  fun_prop

#print axioms elbow_support

end
end KiwiLean.P5e.TubeD
