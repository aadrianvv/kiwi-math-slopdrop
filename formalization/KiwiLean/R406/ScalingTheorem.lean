import KiwiLean.R406.Indicator
import KiwiLean.R406.FactorComplex

/-! The simultaneous scaling theorem for the folded real and nonreal
equations of the three-ray problem. The normalization is the logarithm
of the negative-axis modulus relative to its value at −1. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace Scaling

variable {a : ℝ} {g C : ℂ → ℂ}

theorem Coupled.indicators {n : ℕ} {A : ℂ → ℂ} (J : Coupled a n g C A) :
    ∃ L, Tendsto L atTop atTop ∧ ScaledIndicator L a 1 g ∧
      ScaledIndicator L a (2*n/weight a) C :=
  ⟨level g,J.main.level_big,J.main.indicator J.main.level_big J.tracks.1,
    J.factor.indicator J.main.level_big J.tracks.2⟩

theorem real_indicators (p : OpenGap a) (R : Radial g) (S : Radial C)
    (fold : ∀ z, C (rot a*z) * C (rot (-a)*z) = (1-g z)^2) :
    ∃ L, Tendsto L atTop atTop ∧ ScaledIndicator L a 1 g ∧
      ScaledIndicator L a (2*1/weight a) C := by
  simpa only [Nat.cast_one] using
    (Coupled.indicators ⟨p,R,S,linear_drive,fold⟩)

theorem complex_indicators {κ : ℂ} (p : OpenGap a) (R : Radial g) (S : Radial C)
    (fold : ∀ z, C (rot a*z) * C (rot (-a)*z) = Continuant.quadratic κ (g z)^2) :
    ∃ L, Tendsto L atTop atTop ∧ ScaledIndicator L a 1 g ∧
      ScaledIndicator L a (2*2/weight a) C := by
  simpa only [Nat.cast_ofNat] using
    (Coupled.indicators ⟨p,R,S,quadratic_drive κ,fold⟩)

#print axioms real_indicators
#print axioms complex_indicators

end Scaling
end KiwiLean.R406
