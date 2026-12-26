import KiwiLean.S0047.NativePair21MemoData
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem mcheck5_7 : ((memoTab5.toList.drop 21).take 2).all memoGood = true := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
