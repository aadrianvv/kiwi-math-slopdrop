import KiwiLean.R404.Dec26OrdinaryClosedContinua
import KiwiLean.R404.Dec26OrdinaryPaddedListLimits
import Mathlib.Topology.MetricSpace.Closeds

/-! No independently postulated structure of limiting components:
positive macroscopic diameter and being a single continuum persist
under actual Hausdorff convergence of compact closed-hex footprints. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryListLimit
open MeasureTheory Set TopologicalSpace Metric Topology Filter
open scoped ENNReal
variable {Y:Type*} [MetricSpace Y]

theorem closed_large_cloud (d:ℝ) : IsClosed {K:NonemptyCompacts Y|d≤diam (K:Set Y)} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro K miss
  change ¬d≤diam (K:Set Y) at miss
  let r:=(d-diam (K:Set Y))/4
  have pos:0<r := by dsimp [r]; linarith only [lt_of_not_ge miss]
  apply Filter.mem_of_superset (ball_mem_nhds K pos)
  intro L hL
  change ¬d≤diam (L:Set Y)
  apply not_le_of_gt
  have clos : hausdorffDist (L:Set Y) (K:Set Y) < r := hL
  have finite : hausdorffEDist (L:Set Y) (K:Set Y) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded L.nonempty K.nonempty L.isCompact.isBounded K.isCompact.isBounded
  have rad : diam (L:Set Y)≤diam (K:Set Y)+2*r := by
    apply diam_le_of_forall_dist_le (by positivity)
    intro u hu v hv
    obtain ⟨a,ha,ua⟩:=exists_dist_lt_of_hausdorffDist_lt hu clos finite
    obtain ⟨b,hb,vb⟩:=exists_dist_lt_of_hausdorffDist_lt hv clos finite
    have core:=dist_le_diam_of_mem K.isCompact.isBounded ha hb
    have e1:=dist_triangle u a v
    have e2:=dist_triangle a b v
    rw [dist_comm b v] at e2
    linarith only [core,ua,vb,e1,e2]
  dsimp [r] at rad
  linarith only [rad,lt_of_not_ge miss]

def genuineSlot (p:NonemptyCompacts Y)(d:ℝ):Set (NonemptyCompacts Y):=
  {K|K=p ∨ IsPreconnected (K:Set Y) ∧ d≤diam (K:Set Y)}

theorem closed_genuine_slot (p:NonemptyCompacts Y)(d:ℝ): IsClosed (genuineSlot p d) := by
  exact isClosed_singleton.union (closed_preconnected_cloud.inter (closed_large_cloud d))

theorem closed_aesupport_of_weak {T:Type*} [TopologicalSpace T] [MeasurableSpace T]
    [OpensMeasurableSpace T] [PseudoMetrizableSpace T]
    (P:ℕ→ProbabilityMeasure T)(Q:ProbabilityMeasure T)(lim:Tendsto P atTop (𝓝 Q))
    {S:Set T}(closed:IsClosed S)(cover:∀n,(P n:Measure T) Sᶜ=0) :
    ∀ᵐ z ∂(Q:Measure T), z∈S := by
  apply ae_iff.mpr
  apply nonpos_iff_eq_zero.mp
  have pay := ProbabilityMeasure.le_liminf_measure_open_of_tendsto lim closed.isOpen_compl
  refine pay.trans (liminf_le_of_frequently_le' ?_)
  exact (Eventually.of_forall (fun n=>(cover n).le)).frequently

#print axioms closed_genuine_slot
#print axioms closed_aesupport_of_weak
end KiwiLean.R404.OrdinaryListLimit
end
