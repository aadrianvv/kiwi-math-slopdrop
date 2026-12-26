import KiwiLean.R404.RingRoughMeanResult
import KiwiLean.R404.ProfileFromCriticalArms
import KiwiLean.R398.HalfRingComplete
import KiwiLean.R398.HalfRingResult
import KiwiLean.R404.GateFromCriticalArms
import KiwiLean.R404.FiveArea
import KiwiLean.R404.VariableArmWindow

/-! The one-arm normalization, the two-sided four-arm bounds,
the centered gate comparison and the guard stability needed at zero
follow from finite-domain charts alone. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

theorem arm_inputs (charts : DomainCharts) :
    ∃ c d η : ℝ, 0 < c ∧ 0 < d ∧ 0 < η ∧
      Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) c ∧
      DiskPrefactor d η ∧ ArmMenger.CriticalPrices ∧
      (∀ ε : ℝ, 0 < ε → ε < 1/2 → Nolin.Gates.GateLower ε) ∧ GuardStability := by
  obtain ⟨α,d,_,ap,dp,_,_,disk,_⟩ :=
    KiwiLean.R398.oneArm_diameter_of_canonical_Cardy charts markedCardy uniformBankChains
  have pos := lt_min ap one_pos
  have lim := disk.limit pos
  have one := ((lim.eventually_const_lt (half_lt_self dp)).and
    (lim.eventually_lt_const (lt_add_one d))).mono fun _ h => And.intro h.1.le h.2.le
  obtain ⟨_,_,env⟩ := Pivotal.critical_envelope_from_two_sided_order (half_pos dp) one
  obtain ⟨c,cp,order⟩ := PivotalAngle.disk_order charts
  have prices := Switch.critical_prices order (Five.tests_of_sharp cp order env)
  exact ⟨c,d,_,cp,dp,pos,order,disk,prices,
    fun _ => Nolin.Gates.gate_from_critical_arms prices cp order env,
    guard_stability_of_prices env prices⟩

#print axioms arm_inputs
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
