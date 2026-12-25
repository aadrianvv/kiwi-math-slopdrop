import KiwiLean.R404.Dec25CorridorFreeRingFloor
import KiwiLean.R404.Dec25CorridorDiskRadialCore

/-! A lower bound for the actual ranked conditioning denominator at
every fixed positive inner scale, without any four-arm prefactor or
alternating-arm exponent. Arbitrarily many prescribed mesh centers
are allowed provided their true local blocks are disjoint. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set MeasureTheory Filter Rim KiwiLean.R398.Arm
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Classical Topology

theorem ranked_rings_floor_from_rectangles (charts:DomainCharts){ρ η:ℝ}
    (ip:0 < η)(thin:2*η < ρ)(k:ℕ):
    ∃ c:ℝ,0<c ∧ ∀ᶠ R:ℝ in atTop,∀A:Finset Site,A.card≤k →
      (∀i∈A,∀j∈A,i≠j→2*⌊3*ρ*R⌋₊+1≤latticeDist i j) →
        c≤(siteLaw critical).real (Rim.rings (ρ*R) ⌊η*R⌋₊ A):=by
  obtain ⟨c,pos,floor⟩:=free_rings_floor_from_rectangles ip thin k
  obtain ⟨_,_,_,geometry⟩:=fixed_road_scale ip thin
  refine ⟨c,pos,?_⟩
  filter_upwards [floor,geometry] with R f geo A count sep
  obtain ⟨_,_,_,_,_,room,_,_⟩:=geo
  apply (f A count sep).trans
  apply measureReal_mono _ (measure_ne_top _ _)
  intro u hit i hi
  exact included charts room (hit i hi)

#print axioms ranked_rings_floor_from_rectangles
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end
