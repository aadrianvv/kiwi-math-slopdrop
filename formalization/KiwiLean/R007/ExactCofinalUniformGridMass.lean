import KiwiLean.R007.ExactTrueGridUniformFloor
import Mathlib.Analysis.Complex.ExponentialBounds
import KiwiLean.R007.ExactCofinalPriceCoordinates
/-! Uniform positive floor for every strict-margin mesh, as a scalar
statement about genuinely *double-pinned* original arrays. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge.SharedIncoming
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT
open scoped ENNReal Topology
theorem all_fixed_mesh_floor {size:ℕ→ℕ}(S:SharedIncoming (1/4) size)(sc:Tendsto size atTop atTop):
    ∃c:ℝ,0<c ∧ ∀G:ℕ,0<G→∀ᶠ k in atTop,c≤meshCash S G k:=by
  have ap:0<(1/4:ℝ):=by norm_num
  have ab:(1/4:ℝ)<b:=by unfold b;linarith only[log_two_gt_d9]
  let c:=gridFloor ap ab S 1
  have cp:0<c:=grid_floor_pos ap ab S 1
  refine ⟨c/2,half_pos cp,?_⟩;intro G gp
  let t:=uniformKnot (1/4) b G
  let T:=Bool×Option (Fin (G+1))
  let lab:Fin (Fintype.card T)→T:=(Fintype.equivFin T).symm
  have :Nonempty (Fin (Fintype.card T)):=⟨Fintype.equivFin T (false,none)⟩
  have tw(i:Fin (G+1)):1/4≤t i ∧ t i≤b:=uniform_grid_mem ab.le gp i
  have val:=S.true_two_grid_price ap ab sc t (fun i=>(tw i).1) lab (Fintype.equivFin T).symm.surjective 1
  have vv:c≤fixedTwoGridRate (1/4) t lab S.u S.z S.A S.B 1:=true_grid_uniform_floor ap ab S sc t tw lab 1
  exact val.eventually (lt_mem_nhds (lt_of_lt_of_le (half_lt_self cp) vv)) |>.mono fun k h=>h.le
#print axioms all_fixed_mesh_floor

end KiwiLean.R007.BlockFourier.MacroBridge.SharedIncoming
