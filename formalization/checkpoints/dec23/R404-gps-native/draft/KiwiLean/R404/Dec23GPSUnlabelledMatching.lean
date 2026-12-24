import Mathlib.Topology.MetricSpace.Closeds
/-! Raw orbit bags encode all legal permutations of the labels in each
patch. Hausdorff convergence supplies a representative converging to
EVERY chosen limiting labelling, even when there are symmetries.
This does not require the labels themselves to have a limiting law. -/
noncomputable section
open Set Filter Metric TopologicalSpace
open scoped Topology Classical
namespace KiwiLean.R404.GPSLabels

theorem lift_bag {K Z:Type*} [MetricSpace Z] {l:Filter K} (bag:K→NonemptyCompacts Z)
    (limit:NonemptyCompacts Z) (conv:Tendsto bag l (𝓝 limit)) {x:Z} (mem:x∈limit):
    ∃y:K→Z,(∀k,y k∈bag k) ∧ Tendsto y l (𝓝 x):=by
  choose y hy ey using fun k=>(bag k).isCompact.exists_infDist_eq_dist (bag k).nonempty x
  refine ⟨y,hy,Metric.tendsto_nhds.mpr (fun ε pos=>?_)⟩
  filter_upwards [Metric.tendsto_nhds.mp conv ε pos] with k near
  have H:=Metric.infDist_le_hausdorffDist_of_mem mem (edist_ne_top limit (bag k))
  rw [ey k,dist_comm x (y k)] at H
  exact H.trans_lt (by rwa [←NonemptyCompacts.dist_eq,dist_comm])
#print axioms lift_bag
end KiwiLean.R404.GPSLabels
