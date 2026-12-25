import KiwiLean.R404.RingLiteralTipCharge
import KiwiLean.R404.RingUniformTipArms
import KiwiLean.R404.RingPortTolerances
import KiwiLean.R404.RingFourFaults
/-! # Removing four angular endpoint collars costs o(1) jointly, on every large physical board

At each accuracy and ordinary positive mark gap one width is chosen for every
mesh, quadrilateral, configuration side event and Boolean network observable.
The excised intervals are angular subarcs of the two literal exposed banks.
No limit law for the rest of the boundary arcs or for the interior of a
punctured domain is assumed here. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Metric MeasureTheory Real Cardy Boundary KiwiLean.R404.Triangular KiwiLean.R404.Triangular.PivotalAngle
open KiwiLean.R404.Triangular.RimRead KiwiLean.R404.RingTransfer

theorem four_tip_erosion_from_gap (rings : RingGap) {g ep : ℝ} (gp : 0<g) (eps : 0<ep) :
    ∃ h M : ℝ, 0<h ∧ ∀ {V : Set Site} (dom : Domain V), M≤radius V →
      ∀ (D : Pointed V) (a : Triple), 0≤a 0 → a 1≤a 2 →
        g≤a 1-a 0 → g≤2*π-a 2 → ∀ {s : ℝ}, 10*s≤1/4 →
        ∀ (G : Set Config) (read : (Prop × Prop × Prop) → Prop),
          let Q := D.quad dom a
          let C := roundTiles D.toDiskMap s
          |(siteLaw critical).real (G ∩ {w | read (netPanel Q C Q.source Q.target w)}) -
           (siteLaw critical).real (G ∩ {w | read (netPanel Q C (D.openArcBank h (a 0-h))
              (D.openArcBank (a 1+h) (a 2-h)) w)})| < ep := by
  obtain ⟨cut,L,cp,armPrice⟩ := small_tip_arms rings (portRadius_pos gp) (min_le_right ..)
    (div_pos eps eight_pos)
  obtain ⟨h,M,hp,threshold⟩ := port_tolerances (C:=tileConstant) gp cp holder_pos
  refine ⟨h,max L M,hp,?_⟩
  intro V dom large D a a0 ord mid last s hs G read
  obtain ⟨big,wid⟩ := max_le_iff.mp large
  obtain ⟨cutok,far,inner⟩ := threshold (radius V) wid
  have paid := D.literal_tip_charge dom a D.toDiskMap.power_mesh gp a0 ord mid last hp.le cutok far
    (hs.trans_lt quarter_lt_one) (inner s hs) G read
  exact paid.trans_lt (four_faults_lt eps fun i =>
    armPrice dom big D (tips (a 0) (a 1) (a 2) i))

#print axioms four_tip_erosion_from_gap
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed

