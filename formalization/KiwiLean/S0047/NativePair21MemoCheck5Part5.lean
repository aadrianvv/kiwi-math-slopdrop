import KiwiLean.S0047.NativePair21MemoCheck5Part5Leaf0
import KiwiLean.S0047.NativePair21MemoCheck5Part5Leaf1
import KiwiLean.S0047.NativePair21MemoCheck5Part5Leaf2
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem mcheck5_5 : ((memoTab5.toList.drop 15).take 3).all memoGood = true := by
  have E : ((memoTab5.toList.drop 15).take 3) = ((memoTab5.toList.drop 15).take 1) ++ ((memoTab5.toList.drop 16).take 1) ++ ((memoTab5.toList.drop 17).take 1) := by decide +kernel
  rw [E]
  simp only [List.all_append,mcheck5_5_leaf0,mcheck5_5_leaf1,mcheck5_5_leaf2,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
