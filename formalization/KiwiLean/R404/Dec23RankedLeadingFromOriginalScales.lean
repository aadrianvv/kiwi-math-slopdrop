import KiwiLean.R404.Dec23GPSNativeFiniteReadout
import KiwiLean.R404.Dec23NativePriorReduction
import KiwiLean.R404.Dec23PaperArmWindow
import KiwiLean.R404.Dec23NolinPhysicalSquareBootstrap
import KiwiLean.R404.Dec23NolinPhysicalShortcutSix
import KiwiLean.R404.Dec23NolinOneScalePrior
import KiwiLean.R404.Dec23SquareAmplitudeFromGPS
/-! Full-ranked reduction only, **not** a completed R404 proof. No
independent square/disk shape calibration, unordered 4-vs-alternating
comparison, normalization of a biased process, or open/closed shortcut
6-arm field is postulated. No off-critical all-scale tail or lower Kesten product is assumed. The actual unmarked and near-critical GPS
inputs concern the square normalization used in their original works. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular
open Pivotal RectPivotal KiwiLean.R398.Arm

theorem ranked_from_square_seed_and_below_length_words
    {family:Set (GPSQuad.Quad GPSPlane.Plane)} (dense:Dense family)
    (crossing:GPSPlane.positiveQuadInput family (gpsFourArmClock Clock.fourArm))
    (pivotal:PivotalTest.FixedAnnularGPS)
    (arc:ShortcutArcStraightening PhysicalPlane)
    {c η:ℝ} (cp:0<c) (ηp:0<η) (one:DiskPrefactor c η)
    {D:ℝ→Set Site} {B d:ℝ} (rim:PhysicalArm.FacedCircles D B) (dp:0<d)
    (single:Clock.Sharp (fun r=>(siteLaw critical).real (PhysicalArm.alternatingFaces (D r))) d)
    (arms:Nolin.PaperArmUpper D) {ε G u A:ℝ} (eps:ε<1/2)(words:Nolin.BelowLengthWords ε G)
    (up:0<u)(Ap:0<A)
    (product:∀p:Icc (0:ℝ) 1,p≠critical → |(p:ℝ)-(critical:ℝ)|≤u →
       |(p:ℝ)-(critical:ℝ)| *(Nolin.crossingLength ε p:ℝ)^2*
       Nolin.weight critical Nolin.alternatingFour 0 (Nolin.crossingLength ε p)≤A)
    (easy:∀p:Icc (0:ℝ) 1,p≠critical → |(p:ℝ)-(critical:ℝ)|≤u →
        Nolin.easyCross (Nolin.minority p) (Nolin.crossingLength ε p)≤1/1000):
    RankedStaufferProfile := by
  have disks:=PhysicalArm.masks_of_faced_circles rim
  have four:=PhysicalArm.disk_clock_of_faced_circles rim dp single
  obtain ⟨C,V,powers⟩:=Nolin.disk_powers_of_paper disks.error_nonneg arms
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<11/12)
  obtain ⟨e,ep,hwin,V,V0,hsix⟩:=Nolin.windows_from_below_length_only disks powers eps words cp ηp one
  obtain ⟨K,K1,hw⟩:=hwin
  have win:Clock.Window e K:=hw
  have six:LocalSixArmWindow:=Nolin.shortcut_six_from_measured_window ep V0 powers.beta_pos hsix
  have tails:=Nolin.outside_from_nolin_square_seed four up Ap product easy
  obtain ⟨amplitude,pos,sharp⟩:=PivotalTest.square_amplitude_from_raw_gps four pivotal
  obtain ⟨law,gps⟩:=GPSPlane.native_state_from_crossings dense (gpsFourArmClock_eventually_pos pos sharp) crossing
  have macros:=common_macro_disk_laws_from_GPS GPSPlane.nativeEncoding law Clock.fourArm gps sharp arc six cp ηp one ep K1 win
  obtain ⟨joint,ref,rect,positive⟩:=profile_suppliers_from_small_four_window cp ηp one ep K1 win macros tails
  exact nearCritical_profile_with_derived_critical_tail joint ref rect positive

#print axioms ranked_from_fixed_annulus_and_literal_arm_priors
end KiwiLean.R404.Triangular