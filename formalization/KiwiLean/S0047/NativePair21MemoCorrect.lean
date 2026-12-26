import Mathlib.Tactic.IntervalCases
import KiwiLean.S0047.NativePair21MemoCheck0
import KiwiLean.S0047.NativePair21MemoCheck1
import KiwiLean.S0047.NativePair21MemoCheck2
import KiwiLean.S0047.NativePair21MemoCheck3
import KiwiLean.S0047.NativePair21MemoCheck4
import KiwiLean.S0047.NativePair21MemoCheck5
import KiwiLean.S0047.NativePair21MemoCheck6
import KiwiLean.S0047.NativePair21MemoCheck7

namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem memo_correct : memoEval = NativeChars.directEndpoint := by
  apply NativeChars.RecursiveMemo.correct
  · intro u c z h
    contradiction
  · intro u c z h
    obtain ⟨e,he,h1,h2,h3⟩ := NativeChars.indexedMN_cited (memoTable (memoBucket u c)) 8 h
    have H : (memoTable (memoBucket u c)).toList.all memoGood = true := by
      have hb : memoBucket u c < 8 := Nat.mod_lt _ (by decide)
      generalize memoBucket u c = j at hb ⊢
      interval_cases j
      · exact valid0
      · exact valid1
      · exact valid2
      · exact valid3
      · exact valid4
      · exact valid5
      · exact valid6
      · exact valid7
    have ok := of_decide_eq_true (List.all_eq_true.mp H e (by simpa using he))
    simpa only [h1,h2,h3,memoEval] using ok

theorem memo_short_eq : memoShort = short := by
  unfold memoShort short
  rw [memo_correct]

theorem memo_two_signs_eq : memoTwoSigns = portableTwoSigns := by
  unfold memoTwoSigns portableTwoSigns
  rw [memo_short_eq]

#print axioms memo_correct
#print axioms memo_two_signs_eq
end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
