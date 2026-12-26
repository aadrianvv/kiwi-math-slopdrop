import KiwiLean.S0047.NativePair21MemoCheck3Part0
import KiwiLean.S0047.NativePair21MemoCheck3Part1
import KiwiLean.S0047.NativePair21MemoCheck3Part2
import KiwiLean.S0047.NativePair21MemoCheck3Part3
import KiwiLean.S0047.NativePair21MemoCheck3Part4
import KiwiLean.S0047.NativePair21MemoCheck3Part5
import KiwiLean.S0047.NativePair21MemoCheck3Part6
import KiwiLean.S0047.NativePair21MemoCheck3Part7
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem valid3 : memoTab3.toList.all memoGood = true := by
  have E : memoTab3.toList = ((memoTab3.toList.drop 0).take 3) ++ ((memoTab3.toList.drop 3).take 3) ++ ((memoTab3.toList.drop 6).take 3) ++ ((memoTab3.toList.drop 9).take 3) ++ ((memoTab3.toList.drop 12).take 3) ++ ((memoTab3.toList.drop 15).take 3) ++ ((memoTab3.toList.drop 18).take 3) ++ ((memoTab3.toList.drop 21).take 3) := by decide +kernel
  rw [E]
  simp only [List.all_append,mcheck3_0,mcheck3_1,mcheck3_2,mcheck3_3,mcheck3_4,mcheck3_5,mcheck3_6,mcheck3_7,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
