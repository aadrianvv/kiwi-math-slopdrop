import KiwiLean.R406.VorosReflect
import KiwiLean.R406.VorosExponent
import KiwiLean.R406.VorosExamples
import KiwiLean.R406.SpectralPentagon
import KiwiLean.R406.SpectralStrip

/-! At the exceptional angle, the strip estimate forces the defect to vanish and gives an unconditional example. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Voros


theorem exceptional_example : ∃ g, ThreeRays α g := by
  obtain ⟨E,C,s,S⟩ := spectral α_pos α_lt (show 0 ≤ π/5 by positivity) le_rfl
  obtain ⟨c,cp,h⟩ := SpectralData.strip_lower (pair_diff s) (pair_bound s)
  refine ⟨_, S.special ⟨c,cp,fun x xp => ?_⟩⟩
  have B := h x xp
  rwa [ray_value s x] at B

#print axioms exceptional_example

end Voros
end KiwiLean.R406
