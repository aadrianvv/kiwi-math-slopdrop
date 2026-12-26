import KiwiLean.S0047.Finite26PhysicalBriefKeyBound
import KiwiLean.S0047.Finite26SuffixBlock64
import KiwiLean.S0047.Finite26SuffixBlock65
import KiwiLean.S0047.Finite26SuffixBlock66
import KiwiLean.S0047.Finite26SuffixBlock67

namespace KiwiLean.S0047.FiniteAtlas26.Physical
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem cap64 : NativeSuffix.slab64.all notLargeKey = true := by decide +kernel

theorem cap65 : NativeSuffix.slab65.all notLargeKey = true := by decide +kernel

theorem cap66 : NativeSuffix.slab66.all notLargeKey = true := by decide +kernel

theorem cap67 : NativeSuffix.slab67.all notLargeKey = true := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.Physical
