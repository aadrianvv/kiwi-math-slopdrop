import KiwiLean.S0047.Finite26PhysicalRecordBridge
import KiwiLean.S0047.Finite26PhysicalRecord204
import KiwiLean.S0047.Finite26PhysicalRecord210

namespace KiwiLean.S0047.FiniteAtlas26.Physical
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem validFrom204 : ((book.drop 204).take 12).all validRecord = true := by
  rw [dataWindow]
  have cut : ((NativeSuffix.entries.drop 204).take 12) = ((NativeSuffix.entries.drop 204).take 6) ++ ((NativeSuffix.entries.drop 210).take 6) := by rfl
  simp only [cut,List.all_append,RecordData.block204,RecordData.block210,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.Physical
