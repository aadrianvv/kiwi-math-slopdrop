import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.Physical
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def fits34 (v : List ℕ) : Bool := decide (NativeSuffix.limit v ≤ 34)

end
end KiwiLean.S0047.FiniteAtlas26.Physical
