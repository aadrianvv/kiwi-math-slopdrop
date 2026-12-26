import KiwiLean.R404.DriveRootShift

/-! An invertible disk self-map fixing zero is a rotation. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric
namespace Recenter

theorem rotation {f g : ℂ → ℂ}
    (df : DifferentiableOn ℂ f (ball 0 1)) (dg : DifferentiableOn ℂ g (ball 0 1))
    (hf : MapsTo f (ball 0 1) (ball 0 1)) (hg : MapsTo g (ball 0 1) (ball 0 1))
    (ff : f 0 = 0) (gg : g 0 = 0) (inv : LeftInvOn g f (ball 0 1)) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ ball (0:ℂ) 1, f z = u*z := by
  let x : ℂ := 1/2
  have ne : x ≠ 0 := by norm_num [x]
  have lt : ‖x‖ < 1 := by norm_num [x,norm_div]
  have mem := mem_ball_zero_iff.mpr lt
  have small := hf.mono_right ball_subset_closedBall
  have eq : ‖f x‖ = ‖x‖ := by
    refine le_antisymm (Complex.norm_le_norm_of_mapsTo_ball df small ff lt) ?_
    have a := Complex.norm_le_norm_of_mapsTo_ball dg (hg.mono_right ball_subset_closedBall) gg
      (mem_ball_zero_iff.mp (hf mem))
    rwa [inv mem] at a
  have h : ‖dslope f 0 x‖ = 1 := by
    rw [dslope_of_ne _ ne,_root_.slope,vsub_eq_sub,smul_eq_mul,ff,sub_zero,sub_zero,norm_mul,
      norm_inv,eq,inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]
  have e := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div df
    (show MapsTo f (ball 0 1) (closedBall (f 0) 1) by rwa [ff]) mem
    (by rwa [div_one])
  exact ⟨_,h,fun z hz => by simpa only [ff,sub_zero,smul_eq_mul,zero_add,mul_comm z] using e hz⟩

#print axioms rotation

end Recenter

end
end KiwiLean.R404.Triangular.Drive
