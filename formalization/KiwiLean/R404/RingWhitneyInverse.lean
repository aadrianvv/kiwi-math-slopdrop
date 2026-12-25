import KiwiLean.R398.PeelLocalChart
import KiwiLean.R404.RingWhitneyScale
/-! # Converse of the forward chart displacement bound at a Whitney scale -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Metric Real KiwiLean.R404.Triangular KiwiLean.R398.Arm
open KiwiLean.R398.Arm.Transform.Stop KiwiLean.R398.Arm.Transform.Stop.Cardy
open KiwiLean.R398.Arm.Transform.Stop.Peel

theorem project_relative_nearest {V : Set Site} (D : DiskMap V) {z y : ℂ}
    (inside : z∈tileRegion V) (near : dist y z ≤ clearance V z/2048) :
    dist (D.project y) (D.project z) ≤ (4096/clearance V z*dist y z)*(1-‖D.project z‖) := by
  have c := D.clearance_pos inside
  obtain ⟨b,bu,eq⟩ := nearest_unit (D.project z) (mem_ball_zero_iff.mp (D.onto inside))
  have sub := clearance_ball V z
  obtain ⟨L⟩ := Distortion.lift (b:=b) c (D.back.1.mono sub)
    (D.right.injOn.mono (sub.trans subset_closure))
    (fun w hw h => by have h' := mem_ball_zero_iff.mp (D.onto (sub hw)); rw [h,bu] at h'; exact h'.false)
  simpa only [eq] using L.relative c near

#print axioms project_relative_nearest
end KiwiLean.R404.RingTransfer
