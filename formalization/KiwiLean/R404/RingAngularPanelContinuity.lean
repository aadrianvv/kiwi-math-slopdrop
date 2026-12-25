import KiwiLean.R404.RingFourTipFromGap
import KiwiLean.R404.RingAngularPanelGood
/-! # Uniform same-configuration continuity of a punctured Bernoulli contact panel

The perturbation of all three moving angles may be chosen after the
configuration is seen. The one exceptional event remains measurable
and small. This is continuity **on** each physical board, not a
claim that the two-mesh prices in different rough boards coincide. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set MeasureTheory Real Cardy Boundary KiwiLean.R404.Triangular
  KiwiLean.R404.Triangular.PivotalAngle
open KiwiLean.R404.RingTransfer KiwiLean.R404.Triangular.RimRead
theorem angular_panel_continuity_from_gap (rings : RingGap) {g ep : ℝ} (gp : 0<g) (eps : 0<ep) :
    ∃ d M : ℝ, 0<d ∧ ∀ {V : Set Site} (dom : Domain V), M≤radius V →
      ∀ (D : Pointed V) (a : Triple), 0≤a 0 → a 1≤a 2 →
        g≤a 1-a 0 → g≤2*π-a 2 → ∀ {s : ℝ}, 10*s≤1/4 →
        ∃ B : Set Config, MeasurableSet B ∧ (siteLaw critical).real B<ep ∧ ∀ w∉B, ∀ c : Triple,
          (∀ i, |c i-a i|≤d) →
          let P := D.quad dom c; let A := D.quad dom a; let C := roundTiles D.toDiskMap s
          netPanel P C P.source P.target w = netPanel A C A.source A.target w := by
  obtain ⟨h,M,hp,erode⟩ := four_tip_erosion_from_gap rings (half_pos gp) (div_pos eps eight_pos)
  let d := wobble g h
  have dp : 0<d := wobble_pos gp hp
  refine ⟨d,M,dp,?_⟩
  intro V dom vm D a a0 ord gap last s slim
  let C := roundTiles D.toDiskMap s
  apply D.angular_panel_good dom C a dp.le (wobble_double hp.le) eps
  have sm : d≤g/8 := min_le_right ..
  obtain ⟨xp,xo,xm,xl⟩ := expanded_gaps dp.le sm a a0 ord gap last
  dsimp only
  intro i
  have cost := erode dom vm D (expandAngles a d) xp xo xm xl slim univ (portBit i)
  simpa only [C,portEvents,univ_inter] using cost

#print axioms angular_panel_continuity_from_gap
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
