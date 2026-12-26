import KiwiLean.R398.PeelSquareSchwarz
import KiwiLean.R404.QuadScale

/-! A bounded chain of interior balls starts at the origin.
It gives an explicit lower bound on the depth at its endpoint. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

variable {V : Set Site} {x : ℂ} {n : ℕ}

inductive Chain (V : Set Site) : ℕ → ℂ → Prop
  | start : Chain V 0 0
  | step {n x y r} : Chain V n x → 0 < r → ball x r ⊆ tileRegion V →
      dist y x ≤ r/15 → Chain V (n+1) y

theorem Chain.depth (h : Chain V n x) (D : DiskMap V) :
    x ∈ tileRegion V ∧ (1/2:ℝ)^n ≤ D.depth x := by
  induction h with
  | start => exact ⟨D.origin,by simp [DiskMap.depth,D.back_zero]⟩
  | @step n x y r _ rp cover small ih =>
    have diff := D.back.1.mono cover
    have le := Banks.schwarz_close rp diff (D.onto.mono_left cover) small
    rw [pow_succ]
    refine ⟨cover (mem_ball.mpr (by linarith)),?_⟩
    have tri := dist_triangle (D.project y) (D.project x) 0
    rw [dist_zero_right,dist_zero_right] at tri
    have d := D.depth_pos ih.1
    unfold DiskMap.depth at *
    linarith only [tri,d,ih.2,le]

#print axioms Chain.depth

end
end KiwiLean.R404.Triangular.QuadLimit
