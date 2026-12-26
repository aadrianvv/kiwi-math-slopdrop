import KiwiLean.S0047.FiniteTripleTransfer
import KiwiLean.S0047.FiniteStripReconstructionTable

/-! The three-row packets are available throughout degrees 34 to 64,
and separately at degree 32. The two degrees 32 and 35 use the strip
reconstruction for the cases with equal second and third rows. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section

def TripleIndex (i : Fin 55) := i.val = 22 ∨ 24 ≤ i.val
instance (i : Fin 55) : Decidable (TripleIndex i) := by unfold TripleIndex;infer_instance

def TripleData (s : Fin 49) :=
  let i := stripIndex s
  ThreeFits i [3,1,1] ∧ ThreeFits i [3,2,1] ∧
  (ThreeFits i [3,2,1,1] ∨ (i.val+10)%3 = 2 ∧ stripGap s = 2) ∧
  ((i.val+10)%3 = 0 → ThreeFits i [4,3,1,1] ∨ ThreeFits i [5,2,1,1])

instance (s : Fin 49) : Decidable (TripleData s) := by unfold TripleData;infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem triple_data : ∀ s : Fin 49, TripleIndex (stripIndex s) → TripleData s := by decide +kernel

#print axioms triple_data
end
end KiwiLean.S0047.FiniteCore
