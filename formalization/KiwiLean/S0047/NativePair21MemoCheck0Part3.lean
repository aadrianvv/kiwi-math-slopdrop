import KiwiLean.S0047.NativePair21MemoCheck0Part3Leaf0
import KiwiLean.S0047.NativePair21MemoCheck0Part3Leaf1
import KiwiLean.S0047.NativePair21MemoCheck0Part3Leaf2
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem mcheck0_3 : ((memoTab0.toList.drop 9).take 3).all memoGood = true := by
  have E : ((memoTab0.toList.drop 9).take 3) = ((memoTab0.toList.drop 9).take 1) ++ ((memoTab0.toList.drop 10).take 1) ++ ((memoTab0.toList.drop 11).take 1) := by decide +kernel
  rw [E]
  simp only [List.all_append,mcheck0_3_leaf0,mcheck0_3_leaf1,mcheck0_3_leaf2,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
