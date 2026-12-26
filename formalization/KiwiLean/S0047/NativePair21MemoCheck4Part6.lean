import KiwiLean.S0047.NativePair21MemoCheck4Part6Leaf0
import KiwiLean.S0047.NativePair21MemoCheck4Part6Leaf1
import KiwiLean.S0047.NativePair21MemoCheck4Part6Leaf2
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem mcheck4_6 : ((memoTab4.toList.drop 18).take 3).all memoGood = true := by
  have E : ((memoTab4.toList.drop 18).take 3) = ((memoTab4.toList.drop 18).take 1) ++ ((memoTab4.toList.drop 19).take 1) ++ ((memoTab4.toList.drop 20).take 1) := by decide +kernel
  rw [E]
  simp only [List.all_append,mcheck4_6_leaf0,mcheck4_6_leaf1,mcheck4_6_leaf2,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
