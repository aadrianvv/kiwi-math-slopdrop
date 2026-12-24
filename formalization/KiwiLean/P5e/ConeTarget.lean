import KiwiLean.P5e.PlanarRotation

/-! A scale-R compact restart target, a positive distance from the faces. -/
namespace KiwiLean.P5e.Wedge
open KiwiLean.P5d Pieces
noncomputable section

def near (a R : ℝ) : Set (VectorD 2) :=
  {y | ‖axes (y - 1)‖ ≤ 4*R ∧ min (y 0 - 1) (y 1 - 1) ≤ -a*R}

theorem near_closed (a R : ℝ) : IsClosed (near a R) := by
  have hc : Continuous (fun y : VectorD 2 ↦ ‖axes (y - 1)‖) :=
    (axes.continuous.comp (continuous_id.sub continuous_const)).norm
  have hm : Continuous (fun y : VectorD 2 ↦ min (y 0 - 1) (y 1 - 1)) := by fun_prop
  exact (isClosed_le hc continuous_const).inter (isClosed_le hm continuous_const)

#print axioms near_closed
end
end KiwiLean.P5e.Wedge