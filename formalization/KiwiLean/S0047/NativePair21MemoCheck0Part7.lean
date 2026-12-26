import KiwiLean.S0047.NativePair21MemoCheck0Part7Leaf0
import KiwiLean.S0047.NativePair21MemoCheck0Part7Leaf1
import KiwiLean.S0047.NativePair21MemoCheck0Part7Leaf2
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem mcheck0_7 : ((memoTab0.toList.drop 21).take 3).all memoGood = true := by
  have E : ((memoTab0.toList.drop 21).take 3) = ((memoTab0.toList.drop 21).take 1) ++ ((memoTab0.toList.drop 22).take 1) ++ ((memoTab0.toList.drop 23).take 1) := by decide +kernel
  rw [E]
  simp only [List.all_append,mcheck0_7_leaf0,mcheck0_7_leaf1,mcheck0_7_leaf2,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
