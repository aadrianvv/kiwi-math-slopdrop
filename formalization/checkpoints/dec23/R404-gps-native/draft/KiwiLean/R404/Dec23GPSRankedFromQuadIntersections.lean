import KiwiLean.R404.Dec23GPSNativeFiniteReadout
import KiwiLean.R404.Dec23NativePriorReduction

/-! Reduction only. The continuum interface is now replaced by probabilities
of finitely many literal discrete triangular tiling events. The clock is
the very disk clock controlled by the sharp alternating four-arm exponent,
so no independent square/disk shape calibration is assumed here. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular
open Pivotal RectPivotal KiwiLean.R398.Arm

theorem ranked_profile_from_physical_quad_intersections {family : Set (GPSQuad.Quad GPSPlane.Plane)}
    (dense : Dense family)
    (crossing : GPSPlane.positiveQuadInput family (gpsFourArmClock (fun R => Clock.weight (Clock.diskExit R))))
    (arc : ShortcutArcStraightening PhysicalPlane) (six : LocalSixArmWindow) (tails : OffCriticalCrossingDecay)
    {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (one : DiskPrefactor c η)
    {T : ℝ → Set Site} {C d b A δ B : ℝ} (four : Clock.DiskInput T C d)
    (order : Clock.CriticalOrder b A) (stability : Clock.Stability δ B) : RankedStaufferProfile := by
  obtain ⟨e,ep,K',K1,win⟩ := stability.window four order
  obtain ⟨law,gps⟩ := GPSPlane.native_state_from_crossings dense (gpsFourArmClock_eventually_pos four.positive four.center) crossing
  have macros := common_macro_disk_laws_from_GPS GPSPlane.nativeEncoding law _ gps four.center arc six hc hη one ep K1 win
  obtain ⟨joint,ref,rect,positive⟩ := profile_suppliers_from_small_four_window hc hη one ep K1 win macros tails
  exact nearCritical_profile_with_derived_critical_tail joint ref rect positive

#print axioms ranked_profile_from_physical_quad_intersections
end KiwiLean.R404.Triangular
