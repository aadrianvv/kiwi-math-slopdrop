import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.Physical.RecordData
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def Valid (e : NativeSuffix.Entry) : Prop :=
  (e.rows.sum = 26 ∧ e.rows.SortedGE ∧ ∀ x ∈ e.rows, 0 < x ∧ x ≤ 26) ∧
  NativeWeights.classSize 26 e.cls = e.weight ∧
  NativeWeights.twiceSignedRow true NativeWeights.X e.cls = e.sym ∧
  NativeWeights.twiceSignedRow false NativeWeights.X e.cls = e.alt

instance (e : NativeSuffix.Entry) : Decidable (Valid e) := by
  unfold Valid
  infer_instance

def ok (e : NativeSuffix.Entry) : Bool := decide (Valid e)

end
end KiwiLean.S0047.FiniteAtlas26.Physical.RecordData
