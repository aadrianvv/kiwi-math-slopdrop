import KiwiLean.R404.DriveEuler

/-! Express all reverse conformal transitions in one fixed angular
frame. They contract toward zero and compose exactly on nested domains. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
variable {U V W : Set Site} (D : Pointed U) (E : Pointed V) (F : Pointed W)
    {d z : ℂ}

def frame (d : ℂ) (z : ℂ) := d⁻¹ * D.project (E.map (d*z))

theorem rotate_in (unit : ‖d‖ = 1) (hz : ‖z‖ < 1) : d*z ∈ ball (0:ℂ) 1 := by
  rwa [mem_ball,dist_zero_right,norm_mul,unit,one_mul]

theorem frame_id (unit : ‖d‖ = 1) (hz : ‖z‖ < 1) :
    frame D D d z = z := by
  rw [frame,D.left (ball_subset_closedBall (rotate_in unit hz)),inv_mul_cancel_left₀
    (norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero))]

theorem frame_link (unit : ‖d‖ = 1) (hz : ‖z‖ < 1) (sub : W ⊆ V) :
    frame D E d (frame E F d z) = frame D F d z := by
  have inside := tileRegion_mono sub (F.into (rotate_in unit hz))
  rw [frame,frame,mul_inv_cancel_left₀ (norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero)),
    E.right (subset_closure inside)]
  rfl

theorem frame_contract (unit : ‖d‖ = 1) (hz : ‖z‖ < 1) (sub : V ⊆ U) :
    ‖frame D E d z‖ ≤ ‖z‖ := by
  have into : MapsTo E.map (ball 0 1) (tileRegion U) :=
    fun _ mem => tileRegion_mono sub (E.into mem)
  have f : MapsTo (D.project ∘ E.map) (ball 0 1) (closedBall 0 1) :=
    fun _ mem => ball_subset_closedBall (D.onto (into mem))
  have p := Complex.norm_le_norm_of_mapsTo_ball (D.back.1.comp E.regular.1 into)
    f (by simp [E.zero,D.toDiskMap.back_zero]) (mem_ball_zero_iff.mp (rotate_in unit hz))
  rw [frame,norm_mul,norm_inv,unit,inv_one,one_mul]
  simpa only [Function.comp_apply,norm_mul,unit,one_mul] using p

theorem frame_turn {a : ℝ} (tip : D.d = d*ray a) (z : ℂ) :
    frame D E d z = ray a * D.change E ((ray a)⁻¹*z) := by
  have ne := norm_ne_zero_iff.mp ((ray_unit a).trans_ne one_ne_zero)
  rw [Pointed.change,Pointed.relative,tip,mul_assoc,mul_inv_cancel_left₀ ne,
    mul_inv_rev,← mul_assoc,← mul_assoc,mul_inv_cancel₀ ne,one_mul]
  rfl

#print axioms frame_contract

end
end KiwiLean.R404.Triangular.Drive
