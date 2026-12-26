import KiwiLean.R033.SignBlockPriceDefs
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

def exactEvenCells (F:FBM (1/2)){n:ℕ}(z:SignBlock F n):Prop:=
  F.B 0 z.1.1=0 ∧ F.B 0 z.1.2=0 ∧
  (∀j:ℕ,j<n→F.B (2*((j:ℝ)+1)) z.1.1-F.B (2*(j:ℝ)) z.1.1=zeroExtend z.2.1.2 j+zeroExtend z.2.2.2 j) ∧
   ∀j:ℕ,j<n→F.B (2*((j:ℝ)+1)) z.1.2-F.B (2*(j:ℝ)) z.1.2=zeroExtend z.2.1.2 j-zeroExtend z.2.2.2 j
#print axioms exactEvenCells
end KiwiLean.R033
