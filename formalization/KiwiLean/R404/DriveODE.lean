import Mathlib.Analysis.ODE.ExistUnique
import KiwiLean.R404.DrivePositive

/-! Existence of the reverse radial Loewner solution for every
continuous real driver and every terminal point in the open disk. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
open scoped NNReal

def Solves (a : ℝ → ℝ) (T : ℝ) (z : ℂ) (f : ℝ → ℂ) :=
  f T = z ∧ ∀ t ∈ Icc 0 T, ‖f t‖ ≤ ‖z‖ ∧
    HasDerivWithinAt f (velocity (a t) (f t)) (Icc 0 T) t

theorem solve {a : ℝ → ℝ} {T : ℝ} {z : ℂ} (tp : 0 ≤ T) (hz : ‖z‖ < 1)
    (ca : ContinuousOn a (Icc 0 T)) : ∃ f, Solves a T z f := by
  let r := (1+‖z‖)/2
  let d := 1-r
  have rp : 0 < r := by unfold r; positivity
  have rs : r < 1 := by unfold r; linarith
  have dp : 0 < d := sub_pos.mpr rs
  have band (x : ℂ) : d ≤ 1-‖clip r x‖ := sub_le_sub_left (clip_le rp x) _
  let f := fun t x => velocity (a t) (clip r x)
  let L : ℝ≥0 := ⟨2/d,by positivity⟩
  let K : ℝ≥0 := ⟨8/d^2,by positivity⟩
  let start : Icc (0:ℝ) T := ⟨T,tp,le_rfl⟩
  let b : ℝ≥0 := ⟨(2/d)*T,by positivity⟩
  have ok : IsPicardLindelof f start z b 0 L K := by
    constructor
    · intro t _
      apply LipschitzOnWith.of_dist_le_mul
      intro x _ y _
      rw [dist_eq_norm,dist_eq_norm]
      apply (speed_change _ _ dp (band x) (band y)).trans
      rw [sub_self,abs_zero,add_zero]
      change _ ≤ 8/d^2*‖x-y‖
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (clip_lip rp x y) (by norm_num : (0:ℝ) ≤ 4))
        (sq_nonneg d)).trans_eq (by ring)
    · intro x _
      have den (t : ℝ) : ray (a t)-clip r x ≠ 0 :=
        norm_ne_zero_iff.mp (dp.trans_le ((band x).trans (gap _ _))).ne'
      simp only [f,velocity,radial,herglotzRieszKernel_def,sub_zero]
      exact continuousOn_const.mul (((ray_cont.comp_continuousOn ca).add continuousOn_const).div
        ((ray_cont.comp_continuousOn ca).sub continuousOn_const) (fun t _ => den t))
    · exact fun _ _ x _ => speed _ dp (band x)
    change 2/d*max (T-T) (T-0) ≤ 2/d*T-((0:ℝ≥0):ℝ)
    simp [tp]
  obtain ⟨x,xt,der⟩ := ok.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change x T = z at xt
  have small := reverse_control (a:=a) rp rs der
  rw [xt] at small
  refine ⟨x,xt,fun t ht => ⟨small t ht,?_⟩⟩
  have id := clip_id rp ((small t ht).trans (show ‖z‖ ≤ r by unfold r;linarith))
  simpa only [f,id] using der t ht

#print axioms solve

end
end KiwiLean.R404.Triangular.Drive
