import KiwiLean.S0047.Finite26PhysicalRecordBridge
import KiwiLean.S0047.Finite26PhysicalRecord144
import KiwiLean.S0047.Finite26PhysicalRecord150

namespace KiwiLean.S0047.FiniteAtlas26.Physical
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem validFrom144 : ((book.drop 144).take 12).all validRecord = true := by
  rw [dataWindow]
  have cut : ((NativeSuffix.entries.drop 144).take 12) = ((NativeSuffix.entries.drop 144).take 6) ++ ((NativeSuffix.entries.drop 150).take 6) := by rfl
  simp only [cut,List.all_append,RecordData.block144,RecordData.block150,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.Physical
