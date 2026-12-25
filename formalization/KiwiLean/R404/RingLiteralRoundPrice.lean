import KiwiLean.R404.RingRoundTileNetwork
import KiwiLean.R404.RingInnerOuterSeparation
import KiwiLean.R404.PivotalPhysical

/-! # Exact two-positive-price front door at every actual marked quadrilateral
There are no implicit connectivity, boundary, or chart-choice premises.
The only size condition is that the central normalized disk, enlarged
by one lattice tile, fits strictly inside the unit circle. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set MeasureTheory Metric KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel

theorem marked_round_price (μ : Measure Config) [IsFiniteMeasure μ] (G : Set Config)
    {Q : Quad} (marked : MarkedQuad Q) (D : DiskMap Q.sites) {s : ℝ} (small : 10*s < 1)
    (room : 10*s + tileConstant*(radius Q.sites)^(-holder) < 1) :
    μ.real (G ∩ RimRead.switchEvent Q (roundTiles D s)) =
      μ.real (G ∩ RimRead.both Q (roundTiles D s)) - μ.real (G ∩ RimRead.three Q (roundTiles D s)) := by
  obtain ⟨V,dom,P,a,_,_,rfl⟩ := marked
  exact roundTiles_price μ G _ D small (roundTiles_off_banks D P dom a small room)

#print axioms marked_round_price
end KiwiLean.R404.Triangular.PivotalAngle
