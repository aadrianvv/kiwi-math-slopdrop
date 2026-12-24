import KiwiLean.R404.Dec23GPSMovingTime
import KiwiLean.R404.Dec23GPSCalibration
import KiwiLean.R404.TriangularShortcutWeakMacro

/-! GPS mesh-side time slices are an asymptotic input. The large-R threshold
for a valid physical clock is uniform in the bias and the target continuum time. -/

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology

namespace KiwiLean.R404.Triangular

/-- The generic cofinal clock law specialized to the literal encoded lattice and
the GPS time normalization. There is no assumption whatsoever on small R. -/
abbrev GPSCofinalTrajectoryInput {State Traj : Type*}
    [PseudoMetricSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    [PseudoMetricSpace Traj] [MeasurableSpace Traj] [OpensMeasurableSpace Traj]
    {D : ShortcutQuadTopology State} (E : ShortcutCompactQuadStateEncoding D)
    (law : ℝ → ProbabilityMeasure State) (fourArm : ℝ → ℝ) :=
  CofinalJ1.GPSCofinalTrajectoryInput (Traj:=Traj) E.probabilityLaw law
    (fun R p => gpsPhysicalTime fourArm (fun _ => p) R)

theorem GPSCofinalTrajectoryInput.to_weakStateLimit {State Traj : Type*}
    [PseudoMetricSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    [PseudoMetricSpace Traj] [MeasurableSpace Traj] [OpensMeasurableSpace Traj]
    {D : ShortcutQuadTopology State} {E : ShortcutCompactQuadStateEncoding D}
    {law : ℝ → ProbabilityMeasure State} {fourArm : ℝ → ℝ}
    (raw : GPSCofinalTrajectoryInput (Traj:=Traj) E law fourArm) :
    GPSWeakStateLimitInput E law fourArm :=
  CofinalJ1.GPSCofinalTrajectoryInput.to_weakStateLimit raw

theorem physical_time_signed_log (fourArm : ℝ → ℝ) (p : ℝ → Icc (0:ℝ) 1) (R : ℝ) :
    gpsPhysicalTime fourArm p R = GPSMarks.signedLogTime (gpsFourArmClock fourArm R) (p R) := rfl

theorem physical_mark_marginal {fourArm : ℝ → ℝ} {R : ℝ}
    (h : 0 < gpsFourArmClock fourArm R) (p : Icc (0 : ℝ) 1) (hp : (p : ℝ) ∈ Ioo (0:ℝ) 1) :
    MeasurePreserving (fun m => GPSMarks.process (gpsFourArmClock fourArm R) h.le m
       (gpsPhysicalTime fourArm (fun _ => p) R)) GPSMarks.markLaw (siteLaw p) :=
  GPSMarks.signedLogTime_slice h p hp

#print axioms GPSCofinalTrajectoryInput.to_weakStateLimit
#print axioms physical_mark_marginal
/-- A positive asymptotic four-arm constant ensures the physical parameter can
be inverted simultaneously for every interior bias once the mesh is fine. -/
theorem gpsFourArmClock_eventually_pos {fourArm : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun R : ℝ => fourArm R * R^(5/4 : ℝ)) atTop (𝓝 c)) :
    ∀ᶠ R : ℝ in atTop, 0 < gpsFourArmClock fourArm R := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), h.eventually (eventually_gt_nhds hc)] with R hR hprod
  have hf : 0 < fourArm R := by
    by_contra! hF
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hF (Real.rpow_nonneg hR.le _))) hprod
  exact div_pos (Real.rpow_pos_of_pos hR _) hf

#print axioms gpsFourArmClock_eventually_pos
end KiwiLean.R404.Triangular
