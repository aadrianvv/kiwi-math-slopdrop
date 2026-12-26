import KiwiLean.R406.VorosMinimal
import KiwiLean.R406.VorosOmit
import KiwiLean.R406.VorosDivide
import KiwiLean.R406.SpectralRays

/-! The half-integer phase system gives the entire functions in the twisted spectral equation and the examples at every angle through pi over three. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Voros


open Fold

theorem spectral {a δ : ℝ} (ap : 0 < a) (al : a < π/2)
    (dp : 0 ≤ δ) (dl : δ ≤ π/5) : ∃ E C, Solution (arc (2*a)) δ E ∧ SpectralData a δ (canonical E) C := by
  have p := sin_pos_of_pos_of_lt_pi (show 0 < 2*a by linarith) (by linarith)
  obtain ⟨E,s⟩ := (arcKernel p).solve dp
  obtain ⟨C,d,e⟩ := s.divide s.numerator_entire
    (fun i => (s.numerator_zero p (s.pos i).le dl).mpr ⟨i,rfl⟩)
  refine ⟨E,C,s,ap,al,dp,dl,canonical_entire s.pos s.sum,canonical_zero _,
    ?_,s.many,canonical_minimal s.pos s.sum,d,s.omit_ray p d e dl,?_,fun z => (e z).symm⟩
  · intro z hz
    obtain ⟨i,rfl⟩ := canonical_root s.pos s.sum hz
    exact ⟨_,s.pos i,rfl⟩
  have H := (e (0:ℂ)).trans (by simpa only [Complex.ofReal_zero] using s.real_value p 0)
  simpa [canonical_zero,total,arc_zero] using H

theorem acute_examples {a : ℝ} (p : 0 < a) (l : a ≤ π/3) : ∃ g, ThreeRays a g := by
  obtain ⟨E,C,_,S⟩ := spectral p (by linarith [pi_pos]) (le_refl 0) (by positivity)
  exact ⟨_,S.rays l⟩

#print axioms spectral
#print axioms acute_examples
end Voros
end KiwiLean.R406
