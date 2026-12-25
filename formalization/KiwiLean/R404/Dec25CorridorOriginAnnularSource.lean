import KiwiLean.R404.Dec25CorridorRecenteredLaw
import KiwiLean.R404.Dec25CorridorFixedShapeAnnulus
import KiwiLean.R404.Dec25CorridorRankedFromFaces

/-! A genuinely stationary fixed-shape observation suffices. The input
is stated at the origin only: under a.s. convergence to the critical
full-quad state, the ordinary annular four-arm indicator of a fixed
rhombus and disk converges in probability. Its limit is an event on
that state. There are no assumptions on off-center arms, the radial
graph-pairing predicate, conditioning, joint probabilities, or moving
domains. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Filter TopologicalSpace MeasureTheory Rim Clock DiskThreshold GPSBoundary
open KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R398.Arm (critical)
open KiwiLean.R404.GPSRoom
open scoped Topology Classical
variable [MetrizableSpace Bound]

def centeredArmRead (R ρ η:ℝ):Set Config:=
  {w|Nonempty (HexAnnularArms R (physicalHole η) (physicalDisk ρ) w)}

theorem ranked_rings_from_one_origin {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (charts:DomainCharts)(G:ℕ→Ω→Config)(law:∀n,MeasurePreserving (G n) μ (siteLaw critical))
    (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (S:Ω→Bound)(ms:Measurable S)
    (conv:∀ᵐ w ∂μ,Tendsto (fun n=>boundaryFullEncode (R n) (rp n) (G n w)) atTop (𝓝 (S w)))
    (origin:∀ρ η:ℝ,0 < η → 2*η < ρ →
      ∃U:Set Bound,MeasurableSet U ∧ ∀(H:ℕ→Ω→Config)(T:Ω→Bound),
        (∀n,MeasurePreserving (H n) μ (siteLaw critical)) → Measurable T → μ.map T=μ.map S →
        (∀ᵐ w ∂μ,Tendsto (fun n=>boundaryFullEncode (R n) (rp n) (H n w)) atTop (𝓝 (T w))) →
        Tendsto (fun n=>μ.real (errors (H n ⁻¹' centeredArmRead (R n) ρ η) (T ⁻¹' U))) atTop (𝓝 0)):
    ∃ B:Set ℝ,B.Countable ∧ ∀ρ∉B,∃ E:Set ℝ,E.Countable ∧ ∀η∉E,0 < η → 2*η < ρ →
      ∀γ:ℝ,0≤γ→∀(k:ℕ)(y:Fin k→ℝ×ℝ),
        eventCauchy μ (fun n=>G n ⁻¹' Rim.rings (ρ*R n) ⌊η*R n⌋₊
          (Finset.univ.image (fun i=>latticeFloorSite (⌊γ*R n⌋₊+1:ℝ) (y i)))):=by
  apply physical_rings_from_face_tests μ charts G law R rp inf
  intro z ρ η ip gap
  let T:=fun w=>translateBound (-(equilateralCoordinates z)) (S w)
  let H:=fun n w=>shiftConfig (latticeFloorSite (R n) z) (G n w)
  obtain ⟨hl,cv⟩:=recentered_full_state R rp inf G law S conv z
  have eq:=recentered_full_state_law R rp inf G law S ms conv z
  obtain ⟨U,_,ok⟩:=origin ρ η ip gap
  apply eventCauchy_of_read_limit μ _ (T ⁻¹' U)
  have read:=ok H T hl ((continuous_translateBound_fixed _).measurable.comp ms) eq cv
  apply read.congr
  intro n
  have ev:H n ⁻¹' centeredArmRead (R n) ρ η=placedFace G R (fun j=>latticeFloorSite (R j) z) ρ η n:=by
    ext w;exact fixed_physical_annulus (rp n) ip.le _
  rw [ev]

#print axioms ranked_rings_from_one_origin
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end


