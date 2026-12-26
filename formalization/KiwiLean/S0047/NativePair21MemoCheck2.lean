import KiwiLean.S0047.NativePair21MemoCheck2Part0
import KiwiLean.S0047.NativePair21MemoCheck2Part1
import KiwiLean.S0047.NativePair21MemoCheck2Part2
import KiwiLean.S0047.NativePair21MemoCheck2Part3
import KiwiLean.S0047.NativePair21MemoCheck2Part4
import KiwiLean.S0047.NativePair21MemoCheck2Part5
import KiwiLean.S0047.NativePair21MemoCheck2Part6
import KiwiLean.S0047.NativePair21MemoCheck2Part7
import KiwiLean.S0047.NativePair21MemoCheck2Part8
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem valid2 : memoTab2.toList.all memoGood = true := by
  have E : memoTab2.toList = ((memoTab2.toList.drop 0).take 3) ++ ((memoTab2.toList.drop 3).take 3) ++ ((memoTab2.toList.drop 6).take 3) ++ ((memoTab2.toList.drop 9).take 3) ++ ((memoTab2.toList.drop 12).take 3) ++ ((memoTab2.toList.drop 15).take 3) ++ ((memoTab2.toList.drop 18).take 3) ++ ((memoTab2.toList.drop 21).take 3) ++ ((memoTab2.toList.drop 24).take 1) := by decide +kernel
  rw [E]
  simp only [List.all_append,mcheck2_0,mcheck2_1,mcheck2_2,mcheck2_3,mcheck2_4,mcheck2_5,mcheck2_6,mcheck2_7,mcheck2_8,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
