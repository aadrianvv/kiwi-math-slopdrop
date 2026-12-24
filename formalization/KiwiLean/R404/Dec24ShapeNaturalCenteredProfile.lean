import KiwiLean.R404.Dec24ShapeExpectedCenteredConvergence
import KiwiLean.R404.Dec24ShapeNaturalExponential
/-! The literal limiting expected centered shape along any cofinal series
of exact populations, using only the actual natural-scale spatial limit
and the already-proved conditional-radius estimate. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
attribute [local instance] shapeWeakMeasurable shapeWeakBorel
theorem actual_natural_centered_profile {Λ:ℝ}(tail:CompactRadiusTail Λ 1 1)
    (n:ℕ→ℕ)(p:ℕ→Set.Icc (0:ℝ) 1)(pos:∀i,0<fullVolumeMass (p i) (n i))
    (large:Tendsto n atTop atTop)
    (bias:∀ᶠ i:ℕ in atTop, |((p i:ℝ)-1/2)*(n i:ℝ)^(36/91:ℝ)|≤Λ)
    {Q:ProbabilityMeasure ShapeSpace}
    (weak:Tendsto (fun i=>exactShapeWeakLaw (p i) (n i) (shapeNaturalScale (n i)) (pos i)) atTop (𝓝 Q)):
    Tendsto (fun i=>expectedCenteredProfile (exactShapeWeakLaw (p i) (n i) (shapeNaturalScale (n i)) (pos i)))
      atTop (𝓝 (expectedCenteredProfile Q)):=by
  let P i:=exactShapeWeakLaw (p i) (n i) (shapeNaturalScale (n i)) (pos i)
  obtain ⟨C,_,T⟩:=actual_natural_exponential tail
  have H:∀ᶠ i:ℕ in atTop,∀k:ℕ,(P i:Measure ShapeSpace) (shapeGood k)ᶜ≤
      ENNReal.ofReal (C*Real.exp (-(shapeRate/4)*(k:ℝ))):=by
    filter_upwards [large.eventually T,bias] with i ti bi
    exact ti (p i) bi (pos i)
  obtain ⟨N,hN⟩:=eventually_atTop.mp H
  have WS:Tendsto (fun i=>P (i+N)) atTop (𝓝 Q):=(tendsto_add_atTop_iff_nat N).mpr weak
  exact (tendsto_add_atTop_iff_nat N).mp (expected_centered_of_uniform_tail WS (show 0<shapeRate/4 by have :=shapeRate_pos;linarith) (fun i=>hN (i+N) (by omega)))
#print axioms actual_natural_centered_profile
end KiwiLean.R404.Triangular.Shape
