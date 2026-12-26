import Mathlib.Analysis.ODE.Gronwall
import KiwiLean.R404.DriveLocalFlow

/-! Reverse trajectories for one continuous driver are unique. Changing
the terminal time changes the initial value by a controlled amount. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
open scoped NNReal
variable {a : ℝ → ℝ} {S T d : ℝ} {z : ℂ} {f g : ℝ → ℂ}

theorem reflected (h : Solves a T z f) (le : S ≤ T)
    (t : ℝ) (ht : t ∈ Icc (-S) 0) :
    HasDerivWithinAt (fun x => f (-x)) (-velocity (a (-t)) (f (-t))) (Icc (-S) 0) t := by
  have maps : MapsTo Neg.neg (Icc (-S) 0) (Icc 0 T) := by
    intro x hx
    exact ⟨neg_nonneg.mpr hx.2,(neg_le.mp hx.1).trans le⟩
  simpa only [Function.comp_def,neg_one_smul] using
    (h.2 _ (maps ht)).2.scomp t (hasDerivAt_neg t).hasDerivWithinAt maps

theorem reverse_estimate (h : Solves a S z f) (j : Solves a T z g)
    (sp : 0 ≤ S) (le : S ≤ T) (dp : 0 < d) (band : d ≤ 1-‖z‖) :
    ‖f 0 - g 0‖ ≤ 2/d*(T-S)*Real.exp (4/d^2*S) := by
  let K : ℝ≥0 := ⟨4/d^2,by positivity⟩
  let A := fun _ : ℝ => {x : ℂ | ‖x‖ ≤ ‖z‖}
  let v := fun t x => -velocity (a (-t)) x
  have lip (t : ℝ) (_ : t ∈ Ico (-S) 0) : LipschitzOnWith K (v t) (A t) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm]
    unfold v
    rw [neg_sub_neg,norm_sub_rev]
    change _ ≤ 4/d^2*‖x-y‖
    simpa only [sub_self,abs_zero,add_zero,div_mul_eq_mul_div] using
      speed_change (a (-t)) (a (-t)) dp (band.trans (sub_le_sub_left hx _))
        (band.trans (sub_le_sub_left hy _))
  have hs := reflected h le_rfl
  have ht := reflected j le
  have start : dist (f (- -S)) (g (- -S)) ≤ 2/d*(T-S) := by
    rw [neg_neg,dist_eq_norm,h.1,← j.1]
    exact flow_speed j dp band sp le le_rfl
  have e := dist_le_of_trajectories_ODE_of_mem lip
    (fun t m => (hs t m).continuousWithinAt)
    (fun t m => (hs t (Ico_subset_Icc_self m)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem m))
    (fun t m => (h.2 _ ⟨neg_nonneg.mpr m.2.le,neg_le.mp m.1⟩).1)
    (fun t m => (ht t m).continuousWithinAt)
    (fun t m => (ht t (Ico_subset_Icc_self m)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem m))
    (fun t m => (j.2 _ ⟨neg_nonneg.mpr m.2.le,(neg_le.mp m.1).trans le⟩).1)
    start 0 (right_mem_Icc.mpr (neg_nonpos.mpr sp))
  simpa [show (K:ℝ) = 4/d^2 from rfl,dist_eq_norm] using e

#print axioms reverse_estimate

end
end KiwiLean.R404.Triangular.Drive
