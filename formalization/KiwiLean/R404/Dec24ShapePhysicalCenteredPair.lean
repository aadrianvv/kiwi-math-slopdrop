import KiwiLean.R404.Dec24ShapeRandomCenteredConvergence
import KiwiLean.R404.Dec24ShapeFiniteVarianceIdentity
import KiwiLean.R404.Dec24ShapeRelativeGyrationProfiles
/-! Natural shape supplement: actual Euclidean centers converge *jointly*
with the full translated random counting measure (before averaging).
This is distinct from convergence of the deterministic averaged profile.
The compact relative equivalents and finite Euclidean variance identity
are imported unchanged. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
attribute [local instance] shapeWeakMeasurable shapeWeakBorel
abbrev ShapePhysicalPlane:=EuclideanSpace ℝ (Fin 2)
local instance physicalWeakMeasurable:MeasurableSpace (FiniteMeasure ShapePhysicalPlane):=borel _
local instance physicalWeakBorel:BorelSpace (FiniteMeasure ShapePhysicalPlane):=⟨rfl⟩
local instance physicalPairCountable:SecondCountableTopologyEither ShapePhysicalPlane (FiniteMeasure ShapePhysicalPlane):=⟨Or.inl inferInstance⟩
local instance axialPairCountable:SecondCountableTopologyEither (ℝ×ℝ) ShapeSpace:=⟨Or.inl inferInstance⟩
def jointPhysical (q:(ℝ×ℝ)×ShapeSpace):ShapePhysicalPlane×FiniteMeasure ShapePhysicalPlane:=
  (shapePhysicalChart q.1,q.2.map shapePhysicalChart)
theorem continuous_jointPhysical:Continuous jointPhysical:=
  (continuous_shapePhysicalChart.comp continuous_fst).prodMk ((FiniteMeasure.continuous_map continuous_shapePhysicalChart).comp continuous_snd)
def physicalCenterShapeLaw (P:ProbabilityMeasure ShapeSpace):ProbabilityMeasure (ShapePhysicalPlane×FiniteMeasure ShapePhysicalPlane):=
  (P.map jointCenter).map jointPhysical
theorem physical_center_and_shape_of_common {z:ℝ}(tail:CompactRadiusTail (|z|+1) 1 1)
    (n:ℕ→ℕ)(p:ℕ→Set.Icc (0:ℝ) 1)(hn:∀i,0<n i)(pos:∀i,0<fullVolumeMass (p i) (n i))
    (large:Tendsto n atTop atTop)(lim:Tendsto (fun i=>rawNaturalBias (n i) (p i)) atTop (𝓝 z))
    (Q:ProbabilityMeasure ShapeSpace)(common:∀s:ShapeExactSequence z 1,Tendsto s.law atTop (𝓝 Q)):
    Tendsto (fun i=>physicalCenterShapeLaw (exactShapeWeakLaw (p i) (n i) (shapeNaturalScale (n i)) (pos i)))
      atTop (𝓝 (physicalCenterShapeLaw Q)):=by
  let s:=naturalSequence n p hn pos large lim
  have raw:∀ᶠ i:ℕ in atTop,|rawNaturalBias (n i) (p i)|≤|z|+1:=
    (lim.abs.eventually_lt_const (show |z| < |z|+1 by linarith)).mono fun _ h=>h.le
  have W:=actual_natural_joint_centered tail n p pos large raw (common s)
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ W continuous_jointPhysical
#print axioms physical_center_and_shape_of_common
#print axioms relative_gyrations_uniform_on_compact
#print axioms empirical_gyration_centered_sites
end KiwiLean.R404.Triangular.Shape
