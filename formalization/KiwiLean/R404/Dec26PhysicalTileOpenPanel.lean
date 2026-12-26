import KiwiLean.R404.Dec26PhysicalTilePortLaw
import KiwiLean.R404.Dec26FiniteCriticalJointPrices

/-! Finite signed joint prices for arbitrarily thin positive apertures,
from only the ordinary unmarked full-hex CCK component lists. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead KiwiLean.R404.GPSRoom
open KiwiLean.R398.Arm (critical)
open scoped ENNReal Topology Classical

theorem finite_open_from_full_hexes {Ω I:Type*}
    [MeasurableSpace Ω][Fintype I](μ:Measure Ω)[IsFiniteMeasure μ]
    (F:ℕ→Ω→Config)(mp:∀n,MeasurePreserving (F n) μ (siteLaw critical))
    (Q:I→Query)(source:∀i,HexCutoffList μ F (Q i).domain (Q i).colour)(accept:(I→Bool)→Prop){h:ℝ}(hp:0<h):
    ∃q:I→ℝ, (∀i,0<q i ∧ q i<h) ∧ ∃v:ℝ,Tendsto (fun n=>(siteLaw critical).real
      {x|accept (fun i=>decide (x∈(Q i).openAt (q i) (q i) n))}) atTop (𝓝 v):=by
  choose q pos small read using fun i=>one_critical_hex_read μ F (fun n=>(mp n).measurable)
    (Q i) (source i) hp
  refine ⟨q,fun i=>⟨pos i,small i⟩,?_⟩
  exact finite_prices_from_common_coupling μ (siteLaw critical) F mp (fun i=>(Q i).openAt (q i) (q i))
    (fun i n=>measurable_colourCross ..) read accept

#print axioms finite_open_from_full_hexes
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
