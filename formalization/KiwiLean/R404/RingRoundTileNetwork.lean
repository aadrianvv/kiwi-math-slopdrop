import KiwiLean.R404.RingRoundContinuum
import KiwiLean.R404.RingWholeHexShadow
import KiwiLean.R404.RingPositivePrices
import KiwiLean.R404.RingPhysicalCollars

/-! # One intrinsic punctured-disk network, with no switch observations

The switched sites are all hexagons meeting the actual continuum
pullback of one fixed closed round disk. They form a connected
lattice set, including when a curve runs through a hexagonal corner.
Consequently the switched crossing price is precisely the difference
of two positive joint exterior connectivity prices. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set MeasureTheory Metric KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel

theorem roundTiles_connected {V : Set Site} (D : DiskMap V) {s : ℝ} (small : 10*s < 1) :
    ∀ x ∈ roundTiles D s, ∀ y ∈ roundTiles D s, Walk (roundTiles D s) x y :=
  fun _ hx _ hy => whole_shadow_walk (roundRegion_preconnected D small.le) hx hy

theorem roundTiles_price (μ : Measure Config) [IsFiniteMeasure μ] (G : Set Config) (Q : Quad)
    (D : DiskMap Q.sites) {s : ℝ} (sm : 10*s < 1)
    (off : Disjoint (roundTiles D s) (Q.source ∪ Q.target)) :
    μ.real (G ∩ RimRead.switchEvent Q (roundTiles D s)) =
      μ.real (G ∩ RimRead.both Q (roundTiles D s)) - μ.real (G ∩ RimRead.three Q (roundTiles D s)) := by
  have eq : RimRead.switchEvent Q (roundTiles D s) = RimRead.triple Q (roundTiles D s) :=
    Set.ext (RimRead.paint_switch Q _ (roundTiles_sub D sm) (roundTiles_connected D sm) off)
  rw [eq,RimRead.hit_price]

#print axioms roundTiles_connected
#print axioms roundTiles_price
end KiwiLean.R404.Triangular.PivotalAngle


