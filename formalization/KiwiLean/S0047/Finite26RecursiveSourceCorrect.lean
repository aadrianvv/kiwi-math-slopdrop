import Mathlib.Tactic.IntervalCases
import KiwiLean.S0047.Finite26RecursiveSourceValidated0
import KiwiLean.S0047.Finite26RecursiveSourceValidated1
import KiwiLean.S0047.Finite26RecursiveSourceValidated2
import KiwiLean.S0047.Finite26RecursiveSourceValidated3
import KiwiLean.S0047.Finite26RecursiveSourceValidated4
import KiwiLean.S0047.Finite26RecursiveSourceValidated5
import KiwiLean.S0047.Finite26RecursiveSourceValidated6
import KiwiLean.S0047.Finite26RecursiveSourceValidated7

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem correct_with_prior (hprior : NativeSuffix.fitted = NativeChars.directEndpoint) :
    eval = NativeChars.directEndpoint := by
  apply NativeChars.RecursiveMemo.correct
  · intro u c z h
    by_cases q : eligible c
    · have h' : NativeSuffix.cache u c = some z := by simpa only [prior,ite_eq_left q] using h
      calc
        NativeChars.directEndpoint u c = NativeSuffix.fitted u c :=
          congrFun (congrFun hprior.symm u) c
        _ = z := by simp only [NativeSuffix.fitted,NativeChars.EndpointOracle.read,h',Option.getD_some]
    · simp [prior,q] at h
  · intro u c z h
    by_cases q : eligible c
    · have h' : NativeChars.indexedMN (table (bucket u c)) 8 u c = some z := by
        simpa only [extra,ite_eq_left q] using h
      obtain ⟨e,he,h1,h2,h3⟩ := NativeChars.indexedMN_cited (table (bucket u c)) 8 h'
      have allgood : (table (bucket u c)).toList.all good = true := by
        have hb : bucket u c < 8 := Nat.mod_lt _ (by decide)
        generalize bucket u c = j at hb ⊢
        interval_cases j
        · exact val0
        · exact val1
        · exact val2
        · exact val3
        · exact val4
        · exact val5
        · exact val6
        · exact val7
      have ok := of_decide_eq_true (List.all_eq_true.mp allgood e (by simpa using he))
      simpa only [h1,h2,h3,eval] using ok
    · simp [extra,q] at h

#print axioms correct_with_prior

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
