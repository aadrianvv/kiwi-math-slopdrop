import KiwiLean.S0047.NativePair21MemoCheck4Part0
import KiwiLean.S0047.NativePair21MemoCheck4Part1
import KiwiLean.S0047.NativePair21MemoCheck4Part2
import KiwiLean.S0047.NativePair21MemoCheck4Part3
import KiwiLean.S0047.NativePair21MemoCheck4Part4
import KiwiLean.S0047.NativePair21MemoCheck4Part5
import KiwiLean.S0047.NativePair21MemoCheck4Part6
import KiwiLean.S0047.NativePair21MemoCheck4Part7
import KiwiLean.S0047.NativePair21MemoCheck4Part8
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem valid4 : memoTab4.toList.all memoGood = true := by
  have E : memoTab4.toList = ((memoTab4.toList.drop 0).take 3) ++ ((memoTab4.toList.drop 3).take 3) ++ ((memoTab4.toList.drop 6).take 3) ++ ((memoTab4.toList.drop 9).take 3) ++ ((memoTab4.toList.drop 12).take 3) ++ ((memoTab4.toList.drop 15).take 3) ++ ((memoTab4.toList.drop 18).take 3) ++ ((memoTab4.toList.drop 21).take 3) ++ ((memoTab4.toList.drop 24).take 1) := by decide +kernel
  rw [E]
  simp only [List.all_append,mcheck4_0,mcheck4_1,mcheck4_2,mcheck4_3,mcheck4_4,mcheck4_5,mcheck4_6,mcheck4_7,mcheck4_8,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
