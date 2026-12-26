import KiwiLean.S0047.NativePair21MemoCheck1Part0
import KiwiLean.S0047.NativePair21MemoCheck1Part1
import KiwiLean.S0047.NativePair21MemoCheck1Part2
import KiwiLean.S0047.NativePair21MemoCheck1Part3
import KiwiLean.S0047.NativePair21MemoCheck1Part4
import KiwiLean.S0047.NativePair21MemoCheck1Part5
import KiwiLean.S0047.NativePair21MemoCheck1Part6
import KiwiLean.S0047.NativePair21MemoCheck1Part7
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem valid1 : memoTab1.toList.all memoGood = true := by
  have E : memoTab1.toList = ((memoTab1.toList.drop 0).take 3) ++ ((memoTab1.toList.drop 3).take 3) ++ ((memoTab1.toList.drop 6).take 3) ++ ((memoTab1.toList.drop 9).take 3) ++ ((memoTab1.toList.drop 12).take 3) ++ ((memoTab1.toList.drop 15).take 3) ++ ((memoTab1.toList.drop 18).take 3) ++ ((memoTab1.toList.drop 21).take 3) := by decide +kernel
  rw [E]
  simp only [List.all_append,mcheck1_0,mcheck1_1,mcheck1_2,mcheck1_3,mcheck1_4,mcheck1_5,mcheck1_6,mcheck1_7,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
