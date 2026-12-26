import KiwiLean.S0047.Finite26PhysicalBook

namespace KiwiLean.S0047.FiniteAtlas26.Physical
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem orderedRecords : (book.map (PhysicalList.Entry.key 26)).IsChain (· > ·) := by decide +kernel

#print axioms orderedRecords

end
end KiwiLean.S0047.FiniteAtlas26.Physical
