import KiwiLean.S0047.NativePair21MemoCheck7Part0
import KiwiLean.S0047.NativePair21MemoCheck7Part1
import KiwiLean.S0047.NativePair21MemoCheck7Part2
import KiwiLean.S0047.NativePair21MemoCheck7Part3
import KiwiLean.S0047.NativePair21MemoCheck7Part4
import KiwiLean.S0047.NativePair21MemoCheck7Part5
import KiwiLean.S0047.NativePair21MemoCheck7Part6
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem valid7 : memoTab7.toList.all memoGood = true := by
  have E : memoTab7.toList = ((memoTab7.toList.drop 0).take 3) ++ ((memoTab7.toList.drop 3).take 3) ++ ((memoTab7.toList.drop 6).take 3) ++ ((memoTab7.toList.drop 9).take 3) ++ ((memoTab7.toList.drop 12).take 3) ++ ((memoTab7.toList.drop 15).take 3) ++ ((memoTab7.toList.drop 18).take 1) := by decide +kernel
  rw [E]
  simp only [List.all_append,mcheck7_0,mcheck7_1,mcheck7_2,mcheck7_3,mcheck7_4,mcheck7_5,mcheck7_6,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
