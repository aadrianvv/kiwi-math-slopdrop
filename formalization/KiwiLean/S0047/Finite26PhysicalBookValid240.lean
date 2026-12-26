import KiwiLean.S0047.Finite26PhysicalRecordBridge
import KiwiLean.S0047.Finite26PhysicalRecord240
import KiwiLean.S0047.Finite26PhysicalRecord246

namespace KiwiLean.S0047.FiniteAtlas26.Physical
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem validFrom240 : ((book.drop 240).take 12).all validRecord = true := by
  rw [dataWindow]
  have cut : ((NativeSuffix.entries.drop 240).take 12) = ((NativeSuffix.entries.drop 240).take 6) ++ ((NativeSuffix.entries.drop 246).take 6) := by rfl
  simp only [cut,List.all_append,RecordData.block240,RecordData.block246,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.Physical
