import KiwiLean.S0047.Finite26PhysicalBriefCap0
import KiwiLean.S0047.Finite26PhysicalBriefCap8
import KiwiLean.S0047.Finite26PhysicalBriefCap16
import KiwiLean.S0047.Finite26PhysicalBriefCap24
import KiwiLean.S0047.Finite26PhysicalBriefCap32
import KiwiLean.S0047.Finite26PhysicalBriefCap40
import KiwiLean.S0047.Finite26PhysicalBriefCap48
import KiwiLean.S0047.Finite26PhysicalBriefCap56
import KiwiLean.S0047.Finite26PhysicalBriefCap64
import KiwiLean.S0047.Finite26SuffixComplete

namespace KiwiLean.S0047.FiniteAtlas26.Physical
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem smallKeys : ((NativeWeights.quickPartitionRows 26 26).drop 287).all notLargeKey = true := by
  rw [NativeSuffix.cover]
  simp only [List.all_append,cap0,cap1,cap2,cap3,cap4,cap5,cap6,cap7,cap8,cap9,cap10,cap11,cap12,cap13,cap14,cap15,cap16,cap17,cap18,cap19,cap20,cap21,cap22,cap23,cap24,cap25,cap26,cap27,cap28,cap29,cap30,cap31,cap32,cap33,cap34,cap35,cap36,cap37,cap38,cap39,cap40,cap41,cap42,cap43,cap44,cap45,cap46,cap47,cap48,cap49,cap50,cap51,cap52,cap53,cap54,cap55,cap56,cap57,cap58,cap59,cap60,cap61,cap62,cap63,cap64,cap65,cap66,cap67,Bool.and_true]

theorem budget34 : ((NativeWeights.quickPartitionRows 26 26).drop 287).all fits34 = true := by
  apply List.all_eq_true.mpr
  intro v hv
  exact decide_eq_true (limit_le_34_of_key v (List.all_eq_true.mp smallKeys v hv))

#print axioms budget34

end
end KiwiLean.S0047.FiniteAtlas26.Physical
