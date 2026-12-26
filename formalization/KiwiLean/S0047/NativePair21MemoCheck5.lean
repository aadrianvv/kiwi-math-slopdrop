import KiwiLean.S0047.NativePair21MemoCheck5Part0
import KiwiLean.S0047.NativePair21MemoCheck5Part1
import KiwiLean.S0047.NativePair21MemoCheck5Part2
import KiwiLean.S0047.NativePair21MemoCheck5Part3
import KiwiLean.S0047.NativePair21MemoCheck5Part4
import KiwiLean.S0047.NativePair21MemoCheck5Part5
import KiwiLean.S0047.NativePair21MemoCheck5Part6
import KiwiLean.S0047.NativePair21MemoCheck5Part7
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem valid5 : memoTab5.toList.all memoGood = true := by
  have E : memoTab5.toList = ((memoTab5.toList.drop 0).take 3) ++ ((memoTab5.toList.drop 3).take 3) ++ ((memoTab5.toList.drop 6).take 3) ++ ((memoTab5.toList.drop 9).take 3) ++ ((memoTab5.toList.drop 12).take 3) ++ ((memoTab5.toList.drop 15).take 3) ++ ((memoTab5.toList.drop 18).take 3) ++ ((memoTab5.toList.drop 21).take 2) := by decide +kernel
  rw [E]
  simp only [List.all_append,mcheck5_0,mcheck5_1,mcheck5_2,mcheck5_3,mcheck5_4,mcheck5_5,mcheck5_6,mcheck5_7,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
