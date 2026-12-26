import KiwiLean.S0047.Finite26PhysicalRecordData

namespace KiwiLean.S0047.FiniteAtlas26.Physical.RecordData
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem block294 : ((NativeSuffix.entries.drop 294).take 4).all ok = true := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.Physical.RecordData
