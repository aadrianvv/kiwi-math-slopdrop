import KiwiLean.S0047.NativePair21MemoCheck0Part0
import KiwiLean.S0047.NativePair21MemoCheck0Part1
import KiwiLean.S0047.NativePair21MemoCheck0Part2
import KiwiLean.S0047.NativePair21MemoCheck0Part3
import KiwiLean.S0047.NativePair21MemoCheck0Part4
import KiwiLean.S0047.NativePair21MemoCheck0Part5
import KiwiLean.S0047.NativePair21MemoCheck0Part6
import KiwiLean.S0047.NativePair21MemoCheck0Part7
import KiwiLean.S0047.NativePair21MemoCheck0Part8
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem valid0 : memoTab0.toList.all memoGood = true := by
  have E : memoTab0.toList = ((memoTab0.toList.drop 0).take 3) ++ ((memoTab0.toList.drop 3).take 3) ++ ((memoTab0.toList.drop 6).take 3) ++ ((memoTab0.toList.drop 9).take 3) ++ ((memoTab0.toList.drop 12).take 3) ++ ((memoTab0.toList.drop 15).take 3) ++ ((memoTab0.toList.drop 18).take 3) ++ ((memoTab0.toList.drop 21).take 3) ++ ((memoTab0.toList.drop 24).take 3) := by decide +kernel
  rw [E]
  simp only [List.all_append,mcheck0_0,mcheck0_1,mcheck0_2,mcheck0_3,mcheck0_4,mcheck0_5,mcheck0_6,mcheck0_7,mcheck0_8,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
