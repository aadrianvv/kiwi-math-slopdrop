import KiwiLean.S0047.Finite26PhysicalRecordBridge
import KiwiLean.S0047.Finite26PhysicalRecord252
import KiwiLean.S0047.Finite26PhysicalRecord258

namespace KiwiLean.S0047.FiniteAtlas26.Physical
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem validFrom252 : ((book.drop 252).take 12).all validRecord = true := by
  rw [dataWindow]
  have cut : ((NativeSuffix.entries.drop 252).take 12) = ((NativeSuffix.entries.drop 252).take 6) ++ ((NativeSuffix.entries.drop 258).take 6) := by rfl
  simp only [cut,List.all_append,RecordData.block252,RecordData.block258,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.Physical
