import KiwiLean.S0047.Finite26PhysicalBook

namespace KiwiLean.S0047.FiniteAtlas26.Physical
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem validFrom24 : ((book.drop 24).take 12).all validRecord = true := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.Physical
