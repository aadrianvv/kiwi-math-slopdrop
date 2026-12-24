import KiwiLean.R404.Dec23GPSCommonCutoffs
import KiwiLean.R404.Dec23FisherWindowAtActualScale
import KiwiLean.R404.TriangularClockNormalization
import KiwiLean.R404.TriangularDerivedCriticalTail

/-! Full ranked conclusion under literature-scale primitives, not a
completed formalization of Stauffer. The record, Fisher, terminal-law,
Fourier, conditional ratio, volume tightness, and shape limits are all
derived rather than posited. The remaining explicit inputs refer only to
ordinary lattice arm/rectangle events, an actual quad trajectory weak
limit, and planar arc straightening. -/
noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal Topology ContDiff
namespace KiwiLean.R404.Triangular
open Pivotal RectPivotal KiwiLean.R398.Arm

def RankedStaufferProfile : Prop :=
  ∃ (cV : ℝ) (F : ℕ → ℝ → ℝ), 0 < cV ∧ CriticalCumulativeLimit cV ∧
      (∀ c, CriticalCumulativeLimit c → c = cV) ∧
      (∀ j, Continuous (F j)) ∧ (∀ x, 0 < F 0 x) ∧
      (∀ x ≠ 0, ContDiffAt ℝ ∞ (F 0) x) ∧ F 0 0 = sizeExponent*cV ∧
      (∀ j (H : ℝ), 0 ≤ H → ∃ B ≥ 0, ∀ x, |F j x| ≤ B*(1+|x|)^(-H)) ∧
      (∀ j (H : ℝ), 0 ≤ H → ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p : Set.Icc (0:ℝ) 1,
        (1+|cardinalityParameter n p|)^H *
          |scaledCardinalityDiff j n p-F j (cardinalityParameter n p)| ≤ ε) ∧
      (∀ H : ℝ, 0 ≤ H → ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p : Set.Icc (0:ℝ) 1,
        (1+|cardinalityParameter n p|)^H *
          |(n:ℝ)^(187/91:ℝ)*(fullVolumeMass p n/(n:ℝ))-F 0 (cardinalityParameter n p)| ≤ ε) ∧
      (∀ I : Set ℝ, IsCompact I → ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p : Set.Icc (0:ℝ) 1,
        cardinalityParameter n p ∈ I →
          |(n:ℝ)^(187/91:ℝ)*(fullVolumeMass p n/(n:ℝ))/F 0 (cardinalityParameter n p)-1| ≤ ε) ∧
      ∀ j x, F j x = iteratedDeriv j (fun v => v^(-(1+sizeExponent)) * F 0 (x*v^parameterExponent)) 1

/-- The prior one-arm disk form is native in the optional adapter below.
The 4-arm disk law, critical order, near-critical stability, and GPS
crossing-clock normalization are distinct; none is silently conflated. -/
theorem ranked_profile_from_GPS_and_lattice_priors {State Traj:Type*}
    [PseudoMetricSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    [PseudoMetricSpace Traj] [MeasurableSpace Traj] [OpensMeasurableSpace Traj]
    {D:ShortcutQuadTopology State} (E:ShortcutCompactQuadStateEncoding D) (law:ℝ→ProbabilityMeasure State)
    (gps:GPSWeakTrajectoryInput (Traj:=Traj) E law Clock.fourArm)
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

#print axioms ranked_profile_from_GPS_and_lattice_priors
end KiwiLean.R404.Triangular
