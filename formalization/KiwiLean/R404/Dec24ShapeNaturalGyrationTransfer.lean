import KiwiLean.R404.Dec24ShapeNaturalExponential
import KiwiLean.R404.Dec24ShapeGyrationMomentEndpoint
/-! Gyration at the true natural scale along arbitrary cofinal
populations. Compact bias and weak convergence imply all real positive
moments; no exponential tail is imposed on the finitely many early laws. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
attribute [local instance] shapeWeakMeasurable shapeWeakBorel
theorem natural_gyration_and_all_moments {Λ:ℝ}(tail:CompactRadiusTail Λ 1 1)
    (n:ℕ→ℕ)(p:ℕ→Set.Icc (0:ℝ) 1)(pos:∀i,0<fullVolumeMass (p i) (n i))
    (large:Tendsto n atTop atTop)
    (bias:∀ᶠ i:ℕ in atTop, |((p i:ℝ)-1/2)*(n i:ℝ)^(36/91:ℝ)|≤Λ)
    {ν:ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))}
    (weak:Tendsto (fun i=>exactShapeWeakLaw (p i) (n i) (shapeNaturalScale (n i)) (pos i)) atTop (𝓝 ν)):
    let P:=fun i=>exactShapeWeakLaw (p i) (n i) (shapeNaturalScale (n i)) (pos i)
    Tendsto (fun i=>(P i).map shapeGyration) atTop (𝓝 (ν.map shapeGyration)) ∧
    ∀z:ℝ,0<z→Tendsto (fun i=> ∫ μ,(shapeGyration μ)^z ∂(P i:Measure (FiniteMeasure (ℝ×ℝ)))) atTop
      (𝓝 (∫ μ,(shapeGyration μ)^z ∂(ν:Measure (FiniteMeasure (ℝ×ℝ))))) :=by
  intro P
  obtain ⟨C,C1,T⟩:=actual_natural_exponential tail
  have H:∀ᶠ i:ℕ in atTop,∀k:ℕ,(P i:Measure (FiniteMeasure (ℝ×ℝ))) (shapeGood k)ᶜ≤
      ENNReal.ofReal (C*Real.exp (-(shapeRate/4)*(k:ℝ))):=by
    filter_upwards [large.eventually T,bias] with i ti bi
    exact ti (p i) bi (pos i)
  obtain ⟨N,hN⟩:=eventually_atTop.mp H
  have gw:Tendsto (fun i=>P (i+N)) atTop (𝓝 ν):=(tendsto_add_atTop_iff_nat N).mpr weak
  obtain ⟨W,M⟩:=shapeGyration_weak_and_moments gw C1 (show 0<shapeRate/4 by have :=shapeRate_pos;linarith)
    (fun i=>hN (i+N) (by omega))
  exact ⟨(tendsto_add_atTop_iff_nat N).mp W,fun z zp=>(tendsto_add_atTop_iff_nat N).mp (M z zp)⟩
#print axioms natural_gyration_and_all_moments
end KiwiLean.R404.Triangular.Shape
