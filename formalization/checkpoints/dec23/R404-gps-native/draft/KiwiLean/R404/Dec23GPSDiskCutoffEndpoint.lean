import KiwiLean.R404.Dec23GPSCofinalCutoffs
import KiwiLean.R404.Dec23GPSCofinalTrajectory
import KiwiLean.R404.Dec23NativePriorReduction

/-! Alternative ranked adapter, avoiding an independent square/disk shape calibration.
It requires a genuinely disk-normalized cutoff theorem for the embedded critical
states, NOT an application of an externally square-normalized process theorem. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular
open Pivotal RectPivotal KiwiLean.R398.Arm

def physicalCutoffInput {State : Type*} [MetricSpace State] [MeasurableSpace State] [BorelSpace State]
    {D : ShortcutQuadTopology State} (E : ShortcutCompactQuadStateEncoding D) (fourArm : ℝ → ℝ) : Prop :=
  ∀ τ, ∀ δ > (0:ℝ), ∃ (q : GPSMarks.Mesh → ProbabilityMeasure State) (v : ProbabilityMeasure State),
    Tendsto q (GPSMarks.approaching (gpsFourArmClock fourArm) τ) (𝓝 v) ∧
    ∀ᶠ x in GPSMarks.approaching (gpsFourArmClock fourArm) τ,
      GPSCutoff.CoupledWithin (E.probabilityLaw x.1.val x.1.property x.2) (q x) δ

theorem state_laws_of_physical_cutoffs {State : Type*} [MetricSpace State] [MeasurableSpace State]
    [BorelSpace State] [CompactSpace State] [SecondCountableTopology State] {D : ShortcutQuadTopology State}
    (E : ShortcutCompactQuadStateEncoding D) {fourArm : ℝ → ℝ}
    (pos : ∀ᶠ R in atTop, 0 < gpsFourArmClock fourArm R) (cut : physicalCutoffInput E fourArm) :
    ∃ law : ℝ → ProbabilityMeasure State, GPSWeakStateLimitInput E law fourArm := by
  obtain ⟨law,hl⟩ := GPSMarks.exists_physical_state_laws pos
    (fun x : GPSMarks.Mesh => E.probabilityLaw x.1.val x.1.property x.2) cut
  exact ⟨law,fun p time inside t R hr inf => hl time R hr (fun n => p (R n)) inf (t.comp inf) (inf.eventually inside)⟩

theorem ranked_profile_from_disk_clock_cutoffs {State : Type*} [MetricSpace State] [MeasurableSpace State]
    [BorelSpace State] [CompactSpace State] [SecondCountableTopology State] {D : ShortcutQuadTopology State}
    (E : ShortcutCompactQuadStateEncoding D)
    (cut : physicalCutoffInput E (fun R => Clock.weight (Clock.diskExit R)))
    (arc : ShortcutArcStraightening PhysicalPlane) (six : LocalSixArmWindow) (tails : OffCriticalCrossingDecay)
    {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (one : DiskPrefactor c η)
    {T : ℝ → Set Site} {C d b A δ B : ℝ} (four : Clock.DiskInput T C d)
    (order : Clock.CriticalOrder b A) (stability : Clock.Stability δ B) : RankedStaufferProfile := by
  obtain ⟨e,ep,K',K1,win⟩ := stability.window four order
  obtain ⟨law,gps⟩ := state_laws_of_physical_cutoffs E (gpsFourArmClock_eventually_pos four.positive four.center) cut
  have macros := common_macro_disk_laws_from_GPS E law _ gps four.center arc six hc hη one ep K1 win
  obtain ⟨joint,ref,rect,positive⟩ := profile_suppliers_from_small_four_window hc hη one ep K1 win macros tails
  exact nearCritical_profile_with_derived_critical_tail joint ref rect positive

#print axioms ranked_profile_from_disk_clock_cutoffs
end KiwiLean.R404.Triangular
