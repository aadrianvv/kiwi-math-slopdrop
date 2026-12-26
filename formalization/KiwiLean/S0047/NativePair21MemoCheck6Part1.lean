import KiwiLean.S0047.NativePair21MemoCheck6Part1Leaf0
import KiwiLean.S0047.NativePair21MemoCheck6Part1Leaf1
import KiwiLean.S0047.NativePair21MemoCheck6Part1Leaf2
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem mcheck6_1 : ((memoTab6.toList.drop 3).take 3).all memoGood = true := by
  have E : ((memoTab6.toList.drop 3).take 3) = ((memoTab6.toList.drop 3).take 1) ++ ((memoTab6.toList.drop 4).take 1) ++ ((memoTab6.toList.drop 5).take 1) := by decide +kernel
  rw [E]
  simp only [List.all_append,mcheck6_1_leaf0,mcheck6_1_leaf1,mcheck6_1_leaf2,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
