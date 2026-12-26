import KiwiLean.S0047.NativePair21MemoData
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem mpair2 : (rows2.map (memoTwoSigns 21 u v)).sum = (-1042366633659755323920,974097745624296493200) := by decide +kernel
#print axioms mpair2

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
