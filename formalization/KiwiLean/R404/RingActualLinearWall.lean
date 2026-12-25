import KiwiLean.R404.RingGeneralRimConnector
import KiwiLean.R404.RingLinearWallData
import KiwiLean.R404.RingUniformTipArms
/-! All four data are proved for the genuine conformal chart of a rough
board. There is no exposed-point or regular-boundary hypothesis. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Real Cardy Boundary KiwiLean.R404.Triangular
theorem literal_linear_wall_data {V:Set Site}(D:Pointed V){θ h s H:ℝ}
    (hp:0≤h)(left:H≤θ)(right:θ≤2*π-H)
    (gap:2*(s+tileConstant*(radius V)^(-holder))<H):
    LinearWallData V (D.openArcBank (θ-H) (θ+H)) (D.tipDist θ) h s
      (tileConstant*(radius V)^(-holder)):=by
  refine ⟨D.tipDist_mesh θ,?_,?_,?_⟩
  · intro a ha v out av
    exact D.exposed_at_buffered_mark D.toDiskMap.power_mesh left right gap ha.1 out av ha.2
  · intro x vx close
    exact D.true_near_connector_at θ hp le_rfl vx close
  intro x vx
  exact D.linear_far_wall_connector θ vx
#print axioms literal_linear_wall_data
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
