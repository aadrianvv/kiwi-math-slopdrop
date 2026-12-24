import KiwiLean.R404.Dec24NearCriticalProfileFromPublishedPlane
import KiwiLean.R404.Dec24CanonicalPhysicalDisk
import KiwiLean.R404.Dec24PrintedSignedSource
import KiwiLean.R404.CriticalProfileInputs
import KiwiLean.R404.NormalizedGate
import KiwiLean.R404.CriticalShortcutInputs

/-! # Scalar profile using critical arms and one centered gate estimate

The two disk normalizations refer to the canonical lattice. The clock
conversion and the signed state law use the printed metric. All strip,
length, one-arm and shortcut estimates are derived here from the displayed
inputs. The lower estimate concerns one centered cross at a single threshold.
-/

noncomputable section
namespace KiwiLean.R404.Triangular
open TopologicalSpace GPSQuad Set Filter Function Metric MeasureTheory ProbabilityTheory
open OrdinaryArms DiskThreshold GPSMarks GPSPlane Clock
open scoped ENNReal NNReal Topology ContDiff
variable {Z T : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]

theorem ordinary_inputs_from_critical_arms :
    ∃ e : ℝ, 0 < e ∧ e < 1/2 ∧
    ∀ {ε c d η : ℝ} {h : Z ≃ₜ Bound}, 0 < ε → ε ≤ e → 0 < c → 0 < d →
    Sharp (fun R => Clock.weight (Clock.diskExit R)) c →
    0 < η → KiwiLean.R398.Arm.DiskPrefactor d η →
    ArmMenger.CriticalPaperLimits ArmMenger.centerDisk → Nolin.Gates.GateLower ε →
    Published98 h (fun n => Clock.weight (Clock.diskExit n)) T →
    (∀ t : ℝ, 0 < t → t < 1/2 → ∃ q g γ : ℝ, PublishedStrips t q g γ) ∧
    (∃ G : ℝ, 0 < G ∧ PublishedUpperProduct ε 1 G true) ∧
    PublishedMinorityRectangle ε (Real.exp 1) (1/2) ∧ PublishedOneWord ∧
    ∀ (lam : ℝ) (P : Bool → NearCriticalSpatialPath lam) (L : ℝ),
      ∃ K ≥ L, ∀ (m : ℕ), 0 < m → ∀ y : Fin m → ℝ×ℝ,
        spatialInterior K y → SpatialEq6Inputs P K y := by
  obtain ⟨e,pe,he,input⟩ := RectangleBlock.profile_inputs_from_critical_arms
  refine ⟨e,pe,he,?_⟩
  intro ε c d η h ep le hc hd sharp hη disk paper gate path
  have eh := le.trans_lt he
  have circles := canonical_boundary_circles
  have sharp4 := canonical_annular_sharp sharp
  have oneLimit := disk.limit hη
  have one : ∀ᶠ u : ℝ in atTop, d/2 ≤ u^armExponent * KiwiLean.R398.Arm.diskProb u ∧
      u^armExponent * KiwiLean.R398.Arm.diskProb u ≤ d+1 :=
    ((oneLimit.eventually_const_lt (half_lt_self hd)).and (oneLimit.eventually_lt_const
      (lt_add_one d))).mono fun _ a => ⟨a.1.le,a.2.le⟩
  have land : Nolin.LandedLowerComparison ε := by
    obtain ⟨_,_,env⟩ := Pivotal.critical_envelope_from_two_sided_order (half_pos hd) one
    obtain ⟨E,K,Ep,K1,win⟩ := ArmMenger.four_window_from_critical_orders
      ArmMenger.centerDisk_masks (ArmMenger.critical_orders_from_literature paper) env
    exact Nolin.Gates.landed_of_gate ep eh Ep (zero_lt_one.trans_le K1) win gate
  obtain ⟨family,⟨G,Gp,H⟩,decay,oneWord,E,K,Ep,K1,win⟩ :=
    input ep le hc hd sharp oneLimit paper land
  obtain ⟨q,g,γ,strips⟩ := family ε ep eh
  have cofinal (lam : ℝ) (P : Bool → NearCriticalSpatialPath lam) (L : ℝ) :
      ∃ K ≥ L, ∀ (m : ℕ), 0 < m → ∀ y : Fin m → ℝ×ℝ,
        spatialInterior K y → SpatialEq6Inputs P K y := by
    obtain ⟨ν,all⟩ := path.signed_from_circle_clock circles hc sharp4 lam
    refine cofinal_spatial_eq6_of_shortcuts P ν (fun j => all (P j))
      GPSArc.physical_interior_charts_from_schoenflies hd hη Ep K1 disk win strips ?_ sharp L
    intro m y
    exact critical_shortcuts (fun j => (P j).rounded y) strips sharp paper (half_pos hd) one
  exact ⟨family,⟨G,Gp,H 1 true⟩,decay,oneWord,cofinal⟩

theorem nearCritical_profile_from_critical_arms :
    ∃ e : ℝ, 0 < e ∧ e < 1/2 ∧
    ∀ {ε c d η : ℝ} {h : Z ≃ₜ Bound}, 0 < ε → ε ≤ e → 0 < c → 0 < d →
    Sharp (fun R => Clock.weight (Clock.diskExit R)) c →
    0 < η → KiwiLean.R398.Arm.DiskPrefactor d η →
    ArmMenger.CriticalPaperLimits ArmMenger.centerDisk → Nolin.Gates.GateLower ε →
    Published98 h (fun n => Clock.weight (Clock.diskExit n)) T →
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
      ∀ j x, F j x = iteratedDeriv j (fun v => v^(-(1+sizeExponent)) * F 0 (x*v^parameterExponent)) 1 := by
  obtain ⟨e,pe,he,input⟩ := ordinary_inputs_from_critical_arms (Z := Z) (T := T)
  refine ⟨e,pe,he,?_⟩
  intro ε c d η h ep le hc hd sharp hη disk paper gate path
  obtain ⟨family,⟨G,Gp,upper⟩,decay,oneWord,cofinal⟩ :=
    input ep le hc hd sharp hη disk paper gate path
  exact nearCritical_profile_from_ordinary_sources ep (le.trans_lt he) family upper Gp decay
    (Real.exp_pos _) (by norm_num) one_pos oneWord hc hd canonical_boundary_circles
    (canonical_annular_sharp sharp) (disk.limit hη) cofinal

#print axioms ordinary_inputs_from_critical_arms
#print axioms nearCritical_profile_from_critical_arms
end KiwiLean.R404.Triangular
end
