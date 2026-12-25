import KiwiLean.S0047.EnlargedAdaptiveActual
import KiwiLean.S0047.EnlargedAdaptiveNumbers13
import KiwiLean.S0047.EnlargedAdaptiveNumbers15
import KiwiLean.S0047.EnlargedAdaptiveExact16
import KiwiLean.S0047.EnlargedAdaptiveNumbers17
import KiwiLean.S0047.EnlargedAdaptiveExact18
import KiwiLean.S0047.EnlargedAdaptiveNumbers19
import KiwiLean.S0047.EnlargedAdaptiveExact20
import KiwiLean.S0047.EnlargedAdaptiveNumbers21
namespace KiwiLean.S0047.Adaptive
noncomputable section
open OAI.Saxl OAI.Saxl.Columns

theorem eight_high_nonhooks (n:ℕ) (hn:65≤n) (m:parityIndex n=13 ∨ 15≤parityIndex n ∧ parityIndex n≤21)
    (μ:YoungDiagram) (V:Tableau n μ) (H:(2,0)∈μ) (N:(1,1)∈μ)
    (W:2*parityIndex n+4≤rowPrefix μ 4):
    ∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  apply signed_high_nonhook_of_checked_index n hn _ μ V H N W
  generalize eq:parityIndex n=j at *
  obtain h|⟨L,U⟩:=m
  · rw [h];exact scalars_13
  · interval_cases j
    · exact scalars_15
    · exact all_radii_16
    · exact scalars_17
    · exact all_radii_18
    · exact scalars_19
    · exact all_radii_20
    · exact scalars_21
#print axioms eight_high_nonhooks
end
end KiwiLean.S0047.Adaptive
