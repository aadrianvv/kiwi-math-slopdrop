import KiwiLean.R404.TriangularFisherActualEnvelope
/-! Genuine finite-scale Fisher input at one moving physical radius. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Classical Real
namespace KiwiLean.R404.Triangular
/-- Only primal finite-scale Bernoulli arm and spatial crossing tests; no size
probability appears. All bounds stop at the current reference radius. -/
def FisherGeometry (p:ℝ→Icc (0:ℝ) 1) : Prop :=
  ∃ K k c b d₁ d₂ d₃ ε:ℝ,0≤K ∧ 0<k ∧ 0<c ∧ 0<b ∧ b≤1 ∧ 0<d₁ ∧ 0<d₂ ∧ 0<d₃ ∧ 0<ε ∧
  ∀ᶠ R:ℝ in atTop, ε≤(p R:ℝ) ∧ ε≤1-(p R:ℝ) ∧ ∀s:ℕ,0<s→((4*s:ℕ):ℝ)≤R→
    FisherPublishedInputs s 80 (p R) K k c b d₁ d₂ d₃

end KiwiLean.R404.Triangular
end
