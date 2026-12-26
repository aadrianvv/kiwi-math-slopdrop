import KiwiLean.S0047.Finite26PhysicalBriefKeyBound
import KiwiLean.S0047.Finite26SuffixBlock8
import KiwiLean.S0047.Finite26SuffixBlock9
import KiwiLean.S0047.Finite26SuffixBlock10
import KiwiLean.S0047.Finite26SuffixBlock11
import KiwiLean.S0047.Finite26SuffixBlock12
import KiwiLean.S0047.Finite26SuffixBlock13
import KiwiLean.S0047.Finite26SuffixBlock14
import KiwiLean.S0047.Finite26SuffixBlock15

namespace KiwiLean.S0047.FiniteAtlas26.Physical
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem cap8 : NativeSuffix.slab8.all notLargeKey = true := by decide +kernel

theorem cap9 : NativeSuffix.slab9.all notLargeKey = true := by decide +kernel

theorem cap10 : NativeSuffix.slab10.all notLargeKey = true := by decide +kernel

theorem cap11 : NativeSuffix.slab11.all notLargeKey = true := by decide +kernel

theorem cap12 : NativeSuffix.slab12.all notLargeKey = true := by decide +kernel

theorem cap13 : NativeSuffix.slab13.all notLargeKey = true := by decide +kernel

theorem cap14 : NativeSuffix.slab14.all notLargeKey = true := by decide +kernel

theorem cap15 : NativeSuffix.slab15.all notLargeKey = true := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.Physical
