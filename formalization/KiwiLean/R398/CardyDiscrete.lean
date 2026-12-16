import KiwiLean.R398.CardyGridFit

/-!
# Quantitative Cardy from discrete mid-edge data

The continuous and holomorphic parts of the argument are supplied by
the construction. The remaining input is a single mid-edge observable
with the finite parallelogram identity, the boundary line and crossing
identities, and the two local variation estimates. No limit statement
or analytic interpolation is included in this hypothesis.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section


def Discrete : Prop :=
  ∃ ξ K M : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧ 0 < K ∧
    ∀ (V : Set Site) (dom : Domain V) (D : Pointed V), M ≤ radius V →
      ∀ z : Triple, MidMarks D z → Window z →
        ∃ F, BoundaryControl D dom z F ξ K ∧ Grid.ClosedForm V F ∧ Grid.InteriorControl V F ξ K

theorem Discrete.interpolated (h : Discrete) : Interpolated := by
  obtain ⟨ξ,K,M,xp,xs,kp,obs⟩ := h
  refine ⟨ξ,K,10*K,160*K,M,xp,xs,kp,by positivity,by positivity,?_⟩
  intro V dom D hi q z m w
  obtain ⟨F,f,closed,ctrl⟩ := obs V dom D hi z m w
  obtain ⟨P,p⟩ := closed.integrate dom
  exact ⟨F,_,_,f,p.cells dom D q ctrl kp.le⟩

theorem marked_of_discrete (h : Discrete) : MarkedCardy :=
  marked_of_interpolation h.interpolated

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC
