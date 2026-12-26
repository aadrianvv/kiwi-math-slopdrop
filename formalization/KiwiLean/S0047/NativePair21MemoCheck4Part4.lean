import KiwiLean.S0047.NativePair21MemoCheck4Part4Leaf0
import KiwiLean.S0047.NativePair21MemoCheck4Part4Leaf1
import KiwiLean.S0047.NativePair21MemoCheck4Part4Leaf2
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem mcheck4_4 : ((memoTab4.toList.drop 12).take 3).all memoGood = true := by
  have E : ((memoTab4.toList.drop 12).take 3) = ((memoTab4.toList.drop 12).take 1) ++ ((memoTab4.toList.drop 13).take 1) ++ ((memoTab4.toList.drop 14).take 1) := by decide +kernel
  rw [E]
  simp only [List.all_append,mcheck4_4_leaf0,mcheck4_4_leaf1,mcheck4_4_leaf2,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
