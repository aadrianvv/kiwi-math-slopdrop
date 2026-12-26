import KiwiLean.S0047.NativePair21MemoData
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem mcheck6_6_leaf0 : ((memoTab6.toList.drop 18).take 1).all memoGood = true := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
