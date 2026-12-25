import KiwiLean.R007.ExactScalarMatchedFloor
import KiwiLean.R007.ExactCofinalUniformGridMass
import KiwiLean.R007.ExactCofinalMeshResidual
/-! Original double-area, all-integer late price for every cofinal
limit of the complete early records. The order of quantifiers is
critical: positive margin mass is uniform in the chosen mesh. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge.SharedIncoming
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT
open scoped ENNReal Topology
theorem true_cofinal_complete_floor {size:ℕ→ℕ}(S:SharedIncoming (1/4) size)(sc:Tendsto size atTop atTop)
    (cut:∀k,S.L k=quarterSide (temperature (size k))):
    ∃v:ℝ,0<v ∧ ∀ᶠ k in atTop,v≤completeLatePrice (w:=S.w k) (v:=S.v k) (size k) (S.lp k) (S.x k) (S.y k):=
  matched_positive_floor (S.all_fixed_mesh_floor sc) (S.cofinal_mesh_residual sc cut)
#print axioms true_cofinal_complete_floor

end KiwiLean.R007.BlockFourier.MacroBridge.SharedIncoming


