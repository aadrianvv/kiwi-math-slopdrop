import KiwiLean.R404.Dec24ShapeNaturalCenteredProfile
import KiwiLean.R404.Dec24ShapeNaturalGyrationTransfer
import KiwiLean.R404.Dec24ShapeNaturalSequence
/-! K1613, the literal triangular Euclidean expected centered profile,
radius of gyration, and every positive moment, read off the same
common natural mass-one law. The Bernoulli parameter is allowed to
vary arbitrarily through the window. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
attribute [local instance] shapeWeakMeasurable shapeWeakBorel
def physicalCenteredProfile (P:ProbabilityMeasure ShapeSpace):ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)):=
  (expectedCenteredProfile P).map shapePhysicalChart
theorem physical_center_sub (x y:ℝ×ℝ):shapePhysicalChart (x-y)=shapePhysicalChart x-shapePhysicalChart y:=by
  ext i
  fin_cases i <;> simp [shapePhysicalChart] <;> ring
theorem actual_natural_observables_of_common {z:ℝ}
    (tail:CompactRadiusTail (|z|+1) 1 1)
    (n:ℕ→ℕ)(p:ℕ→Set.Icc (0:ℝ) 1)(npos:∀i,0<n i)(pos:∀i,0<fullVolumeMass (p i) (n i))
    (large:Tendsto n atTop atTop)(bias:Tendsto (fun i=>((p i:ℝ)-1/2)*(n i:ℝ)^(36/91:ℝ)) atTop (𝓝 z))
    {Q:ProbabilityMeasure ShapeSpace}(common:∀s:ShapeExactSequence z 1,Tendsto s.law atTop (𝓝 Q)):
    let P:=fun i=>exactShapeWeakLaw (p i) (n i) (shapeNaturalScale (n i)) (pos i)
    Tendsto (fun i=>(P i).map shapeGyration) atTop (𝓝 (Q.map shapeGyration)) ∧
    (∀q:ℝ,0<q→Tendsto (fun i=>∫μ,(shapeGyration μ)^q ∂(P i:Measure ShapeSpace)) atTop
      (𝓝 (∫μ,(shapeGyration μ)^q ∂(Q:Measure ShapeSpace)))) ∧
    Tendsto (fun i=>physicalCenteredProfile (P i)) atTop (𝓝 (physicalCenteredProfile Q)):=by
  intro P
  have W:Tendsto P atTop (𝓝 Q):=common (naturalSequence n p npos pos large bias)
  have bd:∀ᶠ i:ℕ in atTop,|((p i:ℝ)-1/2)*(n i:ℝ)^(36/91:ℝ)|≤|z|+1:=
    (bias.abs.eventually_lt_const (lt_add_one _)).mono fun _ h=>h.le
  obtain ⟨G,M⟩:=natural_gyration_and_all_moments tail n p pos large bd W
  exact ⟨G,M,((ProbabilityMeasure.continuous_map continuous_shapePhysicalChart).tendsto _).comp
    (actual_natural_centered_profile tail n p pos large bd W)⟩
#print axioms physical_center_sub
#print axioms actual_natural_observables_of_common
end KiwiLean.R404.Triangular.Shape
