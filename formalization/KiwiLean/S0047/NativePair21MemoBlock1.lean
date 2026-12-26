import KiwiLean.S0047.NativePair21MemoData
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem mpair1 : (rows1.map (memoTwoSigns 21 u v)).sum = (-345941382789319917600,332614905092416346400) := by decide +kernel
#print axioms mpair1

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
