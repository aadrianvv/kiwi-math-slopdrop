import KiwiLean.R404.Dec23SparsePhysicalDeck
import KiwiLean.R404.Dec23FixedCartesianDeck
import KiwiLean.R404.Dec23PhysicalOldCircleRead
import KiwiLean.R404.Dec23AreaScaleChange
/-! Unconditioned fixed finite observation on the ORIGINAL common iid
uniform labels: signed whole-plane connections between deterministic
physical disks, and fair outer-circle measures in fixed deterministic
cells. The raw diagram contains no cluster-volume test or pivotal mark. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal Classical Topology BoundedContinuousFunction

structure SignedAreaStencil where
  grid:ℕ
  spacing:ℝ
  rootScale:ℝ
  outerScale:ℝ
  armScale:ℝ
  radiusBound:ℝ

namespace SignedAreaStencil
abbrev V (S:SignedAreaStencil):=CartesianDeck S.grid
def cs (S:SignedAreaStencil):S.V→PhysicalPlane:=deckCenter S.spacing
def far (S:SignedAreaStencil):S.V→Finset S.V:=farCenters S.cs S.armScale S.radiusBound
def guards (S:SignedAreaStencil):Finset S.V:=remoteDiskLabels 0 (16*S.rootScale) S.cs Finset.univ
def active (S:SignedAreaStencil):Finset S.V:=activeCenters S.cs (S.rootScale+S.radiusBound)
def edges (S:SignedAreaStencil):Finset (S.V×S.V):=sparseEdges S.active S.guards S.far
abbrev Data (S:SignedAreaStencil):= (S.edges→Bool)×(S.V→ℝ)×(S.V→ℝ)
def roots (S:SignedAreaStencil)(R:ℝ):=reservoirCore 0 ⌊S.rootScale*R⌋₊
def crop (S:SignedAreaStencil)(R:ℝ):=reservoirCore 0 ⌊S.outerScale*R⌋₊
def observe (S:SignedAreaStencil)(e R:ℝ)(p:Icc (0:ℝ) 1)(v:ArmLabels):S.Data:=
  trueEdgeData (openSites (shortcutThresholdConfig p v)) (S.crop R) (S.roots R) (deckIndex S.grid R S.spacing)
    (fun j=>locatedDisk R (S.cs j) e) (oldCircleGate S.cs (deckIndex S.grid R S.spacing) R (2*S.armScale/3) v)
    (R^(-volumeExponent)) S.edges

theorem measure_observe (S:SignedAreaStencil)(e R:ℝ)(p:Icc (0:ℝ) 1):Measurable (S.observe e R p):=
  measurable_true_signed_edge_data p _ _ _ _ _ (fun _=>(measurable_occupied_circle _ _ _).preimage
    (measurePreserving_shortcutThresholdConfig critical).measurable) _ _

def physicalLabels:ProbabilityMeasure ArmLabels:=⟨shortcutUniformProduct,inferInstance⟩
def law (S:SignedAreaStencil)(e R:ℝ)(p:Icc (0:ℝ) 1):ProbabilityMeasure S.Data:=
  physicalLabels.map (S.observe e R p)
def probe (S:SignedAreaStencil){φ:ℝ→ℝ}(hc:Continuous φ):S.Data→ᵇℝ:=
  (cappedPairDiagram hc S.far (show (0:ℝ)≤1 from zero_le_one)).compContinuous
    ⟨deckPairDiagram S.edges S.guards,continuous_deckDiagram S.edges S.guards⟩

set_option synthInstance.maxSize 512 in
theorem true_common_mean (S:SignedAreaStencil){e:ℝ}{R:ℕ→ℝ}{p:ℕ→Icc (0:ℝ) 1}
    (rp:∀n,0<R n)(grow:Tendsto R atTop atTop)(bp:0<S.rootScale)
    {μ:ProbabilityMeasure S.Data}(measured:Tendsto (fun n=>S.law e (R n) (p n)) atTop (𝓝 μ))
    {φ:ℝ→ℝ}(hc:Continuous φ):
    Tendsto (fun n=>(R n)^2/((S.roots (R n)).card:ℝ)*
       (∫v,S.probe hc (S.observe e (R n) (p n) v) ∂shortcutUniformProduct)) atTop
      (𝓝 (((S.rootScale/10)^2)⁻¹*(∫d,S.probe hc d ∂(μ:Measure S.Data)))):=by
  apply (core_area_scale_limit 0 rp grow bp).mul
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp measured (S.probe hc)).congr
  intro n
  exact integral_map (S.measure_observe e (R n) (p n)).aemeasurable (S.probe hc).continuous.aestronglyMeasurable

#print axioms measure_observe
#print axioms true_common_mean
end SignedAreaStencil
end KiwiLean.R404.Triangular.RecordCross
end
