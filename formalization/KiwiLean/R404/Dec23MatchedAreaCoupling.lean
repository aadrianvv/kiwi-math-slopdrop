import KiwiLean.R404.Dec23HardAreaWindows
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Ordinary *unlabelled* finite-domain ensemble coupling is enough to pass
the discontinuous aperture. At each sample the matching and its finite
cardinality may differ, and no measurable enumeration of the clusters
is required. Only the two actual scalar occupations must be measurable. -/
noncomputable section
namespace KiwiLean.R404.UnmarkedArea
open Set Filter MeasureTheory Metric TopologicalSpace Finset
open scoped ENNReal NNReal Topology BigOperators Classical
variable {X Y:Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y] [Nonempty X]

/-- Joint finite-area and support convergence, plus regularity only of the
tested five levels in its own limiting measure. -/
structure MatchedPart (C:Y→NonemptyCompacts X) (z:Y→X) (w b A:Y→ℝ)
    (lo hi:ℕ→ℝ≥0) (l h:ℝ≥0) where
  position : ℕ→Y
  target : Y
  position_limit : Tendsto position atTop (𝓝 target)
  areas : ℕ→FiniteMeasure X
  area : FiniteMeasure X
  area_limit : Tendsto areas atTop (𝓝 area)
  cell : (area:Measure X) {x|dist (z target) x=w target}=0
  inner : (area:Measure X) {x|b target=viewRadius (C target) x}=0
  outer : (area:Measure X) {x|viewRadius (C target) x=A target}=0
  lowerMass : l≠area.mass
  upperMass : area.mass≠h

variable {C:Y→NonemptyCompacts X} {z:Y→X} {w b A:Y→ℝ} {lo hi:ℕ→ℝ≥0} {l h:ℝ≥0}

def MatchedPart.siteMass (P:MatchedPart C z w b A lo hi l h) (n:ℕ):ℝ≥0:=
  if lo n≤(P.areas n).mass ∧ (P.areas n).mass<hi n then
     (P.areas n) (hardSpatialWindow C z w b A (P.position n)) else 0

def MatchedPart.limitMass (P:MatchedPart C z w b A lo hi l h):ℝ≥0:=
  if l≤P.area.mass ∧ P.area.mass<h then P.area (hardSpatialWindow C z w b A P.target) else 0

theorem MatchedPart.converges (P:MatchedPart C z w b A lo hi l h) (hc:Continuous C) (hz:Continuous z)
    (hw:Continuous w) (hb:Continuous b) (hA:Continuous A) (hl:Tendsto lo atTop (𝓝 l)) (hh:Tendsto hi atTop (𝓝 h)):
    Tendsto P.siteMass atTop (𝓝 P.limitMass):=
  hard_mass_factor P.area_limit hl hh P.lowerMass P.upperMass
    (tendsto_hard_spatial_area hc hz hw hb hA P.area_limit P.position_limit P.cell P.inner P.outer)

/-- The indexing is per configuration, and the lattice equality can use the
matching only after its random stabilization time. These are samplewise
area-count identities, not assumptions of moment/expectation convergence. -/
structure MatchesOccupation (C:Y→NonemptyCompacts X) (z:Y→X) (w b A:Y→ℝ) (lo hi:ℕ→ℝ≥0) (l h:ℝ≥0)
    (a:ℕ→ℝ) (v:ℝ) (norm:ℕ→ℝ) (normLimit:ℝ) where
  count : ℕ
  parts : Fin count→MatchedPart C z w b A lo hi l h
  lattice : ∀ᶠ n:ℕ in atTop,a n=norm n*∑i:Fin count,((parts i).siteMass n:ℝ)
  target : v=normLimit*∑i:Fin count,((parts i).limitMass:ℝ)

theorem matched_occupations_weak {Ω:Type*} [MeasurableSpace Ω] (μ:ProbabilityMeasure Ω)
    (fn:ℕ→Ω→ℝ) (f:Ω→ℝ) (mf:∀n,AEMeasurable (fn n) (μ:Measure Ω)) (m:AEMeasurable f (μ:Measure Ω))
    (hc:Continuous C) (hz:Continuous z) (hw:Continuous w) (hb:Continuous b) (hA:Continuous A)
    (hl:Tendsto lo atTop (𝓝 l)) (hh:Tendsto hi atTop (𝓝 h)) {norm:ℕ→ℝ} {c:ℝ} (nlim:Tendsto norm atTop (𝓝 c))
    (matchings:∀ᵐ ω ∂(μ:Measure Ω),Nonempty (MatchesOccupation C z w b A lo hi l h (fun n=>fn n ω) (f ω) norm c)):
    Tendsto (fun n=>μ.map (fn n)) atTop (𝓝 (μ.map f)):=by
  apply (tendstoInDistribution_of_ae_tendsto mf m ?_).tendsto
  filter_upwards [matchings] with ω ⟨P⟩
  have sums:=tendsto_finsetSum Finset.univ (fun i (_:i∈Finset.univ)=>
    NNReal.continuous_coe.continuousAt.comp ((P.parts i).converges hc hz hw hb hA hl hh))
  rw [P.target]
  exact (nlim.mul sums).congr' (P.lattice.mono (fun _ e=>e.symm))

#print axioms MatchedPart.converges
#print axioms matched_occupations_weak
end KiwiLean.R404.UnmarkedArea
end
