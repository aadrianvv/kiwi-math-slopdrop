import Mathlib.Tactic.IntervalCases
import KiwiLean.S0047.Finite26SuffixValidated0
import KiwiLean.S0047.Finite26SuffixValidated1
import KiwiLean.S0047.Finite26SuffixValidated2
import KiwiLean.S0047.Finite26SuffixValidated3
import KiwiLean.S0047.Finite26SuffixValidated4
import KiwiLean.S0047.Finite26SuffixValidated5
import KiwiLean.S0047.Finite26SuffixValidated6
import KiwiLean.S0047.Finite26SuffixValidated7
import KiwiLean.S0047.Finite26SuffixValidated8
import KiwiLean.S0047.Finite26SuffixValidated9
import KiwiLean.S0047.Finite26SuffixValidated10
import KiwiLean.S0047.Finite26SuffixValidated11
import KiwiLean.S0047.Finite26SuffixValidated12
import KiwiLean.S0047.Finite26SuffixValidated13
import KiwiLean.S0047.Finite26SuffixValidated14
import KiwiLean.S0047.Finite26SuffixValidated15

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem fitted_eq : fitted = NativeChars.directEndpoint := by
  apply NativeChars.EndpointOracle.read_eq
  intro u c z hz
  obtain ⟨e,he,h1,h2,h3⟩ := NativeChars.indexedMN_cited (table (bucket u c)) 11 hz
  have allgood : (table (bucket u c)).toList.all good = true := by
    have hb : bucket u c < 16 := Nat.mod_lt _ (by decide)
    generalize bucket u c = j at hb ⊢
    interval_cases j
    · exact valid0
    · exact valid1
    · exact valid2
    · exact valid3
    · exact valid4
    · exact valid5
    · exact valid6
    · exact valid7
    · exact valid8
    · exact valid9
    · exact valid10
    · exact valid11
    · exact valid12
    · exact valid13
    · exact valid14
    · exact valid15
  have ok := of_decide_eq_true (List.all_eq_true.mp allgood e (by simpa using he))
  change NativeChars.EndpointOracle.step fitted u c = z
  simpa only [h1,h2,h3] using ok

#print axioms fitted_eq

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
