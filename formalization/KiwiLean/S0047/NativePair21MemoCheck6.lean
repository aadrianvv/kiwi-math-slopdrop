import KiwiLean.S0047.NativePair21MemoCheck6Part0
import KiwiLean.S0047.NativePair21MemoCheck6Part1
import KiwiLean.S0047.NativePair21MemoCheck6Part2
import KiwiLean.S0047.NativePair21MemoCheck6Part3
import KiwiLean.S0047.NativePair21MemoCheck6Part4
import KiwiLean.S0047.NativePair21MemoCheck6Part5
import KiwiLean.S0047.NativePair21MemoCheck6Part6
import KiwiLean.S0047.NativePair21MemoCheck6Part7
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem valid6 : memoTab6.toList.all memoGood = true := by
  have E : memoTab6.toList = ((memoTab6.toList.drop 0).take 3) ++ ((memoTab6.toList.drop 3).take 3) ++ ((memoTab6.toList.drop 6).take 3) ++ ((memoTab6.toList.drop 9).take 3) ++ ((memoTab6.toList.drop 12).take 3) ++ ((memoTab6.toList.drop 15).take 3) ++ ((memoTab6.toList.drop 18).take 3) ++ ((memoTab6.toList.drop 21).take 1) := by decide +kernel
  rw [E]
  simp only [List.all_append,mcheck6_0,mcheck6_1,mcheck6_2,mcheck6_3,mcheck6_4,mcheck6_5,mcheck6_6,mcheck6_7,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
