import KiwiLean.S0047.Finite26PhysicalRecordBridge
import KiwiLean.S0047.Finite26PhysicalRecord288
import KiwiLean.S0047.Finite26PhysicalRecord294

namespace KiwiLean.S0047.FiniteAtlas26.Physical
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem validFrom288 : ((book.drop 288).take 10).all validRecord = true := by
  rw [dataWindow]
  have cut : ((NativeSuffix.entries.drop 288).take 10) = ((NativeSuffix.entries.drop 288).take 6) ++ ((NativeSuffix.entries.drop 294).take 4) := by rfl
  simp only [cut,List.all_append,RecordData.block288,RecordData.block294,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.Physical
