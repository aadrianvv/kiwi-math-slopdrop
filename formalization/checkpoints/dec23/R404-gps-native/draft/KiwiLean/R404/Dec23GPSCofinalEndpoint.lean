import KiwiLean.R404.Dec23NativePriorReduction
import KiwiLean.R404.Dec23GPSCofinalTrajectory
noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal Topology ContDiff
namespace KiwiLean.R404.Triangular
open Pivotal RectPivotal KiwiLean.R398.Arm

/-- The prior one-arm disk form is native in the optional adapter below.
The 4-arm disk law, critical order, near-critical stability, and GPS
crossing-clock normalization are distinct; none is silently conflated. -/
theorem ranked_profile_from_cofinal_GPS_and_lattice_priors {State Traj:Type*}
    [PseudoMetricSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    [PseudoMetricSpace Traj] [MeasurableSpace Traj] [OpensMeasurableSpace Traj]
    {D:ShortcutQuadTopology State} (E:ShortcutCompactQuadStateEncoding D) (law:ℝ→ProbabilityMeasure State)
    (gps:GPSCofinalTrajectoryInput (Traj:=Traj) E law Clock.fourArm)
    (arc:ShortcutArcStraightening PhysicalPlane) (six:LocalSixArmWindow) (tails:OffCriticalCrossingDecay)
    {c η:ℝ} (hc:0<c) (hη:0<η) (one:DiskPrefactor c η)
    {T:ℝ→Set Site} {C d b A δ B s K κ:ℝ} {Q N:Clock.OuterTest}
    (four:Clock.DiskInput T C d) (faces:Clock.ShapeInput Q N s K κ)
    (order:Clock.CriticalOrder b A) (stability:Clock.Stability δ B):RankedStaufferProfile:=by
  obtain ⟨e,ep,K',K1,win⟩:=stability.window four order
  obtain ⟨clock,_hc4,limit⟩:=Clock.normalized_clock four faces
  have macros:=common_macro_disk_laws_from_GPS E law Clock.fourArm gps.to_weakStateLimit limit arc six hc hη one ep K1 win
  obtain ⟨joint,ref,rect,positive⟩:=profile_suppliers_from_small_four_window hc hη one ep K1 win macros tails
  exact nearCritical_profile_with_derived_critical_tail joint ref rect positive

#print axioms ranked_profile_from_cofinal_GPS_and_lattice_priors
end KiwiLean.R404.Triangular
