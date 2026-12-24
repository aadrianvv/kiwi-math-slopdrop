import KiwiLean.R404.ShapeFromCriticalArms
import KiwiLean.R404.GateFromCriticalArms
import KiwiLean.R404.SwitchPrices
import KiwiLean.R404.Dec24R398AbsoluteDisk

/-! # Joint scalar and shape conclusion using the checked one-arm result

Both applications use the same printed law and fixed-aspect annulus tests. The
gate comparison is derived using first-failure and block estimates. The one-arm prefactor and power saving are
provided by the existing rank-16 proof on the same site space.
-/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open TopologicalSpace GPSQuad Set Filter Function Metric MeasureTheory ProbabilityTheory OrdinaryArms DiskThreshold GPSMarks GPSPlane Clock
open scoped ENNReal NNReal Topology ContDiff BoundedContinuousFunction
attribute [local instance] shapeWeakMeasurable shapeWeakBorel
variable {Z T:Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]

theorem ranked_from_critical_arms :
    ∀ {c : ℝ} {h : Z ≃ₜ Bound}, 0 < c →
    Sharp (fun R => Clock.weight (Clock.diskExit R)) c →
    Switch.AnnularTests →
    Published98 h (fun n => Clock.weight (Clock.diskExit n)) T →
    (∃ (cV : ℝ) (F : ℕ → ℝ → ℝ), 0 < cV ∧ CriticalCumulativeLimit cV ∧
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
      ∀ j x, F j x = iteratedDeriv j (fun v => v^(-(1+sizeExponent)) * F 0 (x*v^parameterExponent)) 1) ∧
      (∃ Q : ShapeParameter→ProbabilityMeasure ShapeSpace, ShapeCompanionScope Q) := by
  obtain ⟨d,η,hd,hη,disk⟩ := proved_disk_one_arm
  obtain ⟨e,ep,eh,scalar⟩ := nearCritical_profile_from_critical_arms (Z := Z) (T := T)
  obtain ⟨b,bp,_,shape⟩ := shape_companion_from_critical_arms (Z := Z) (T := T)
  intro c h hc sharp tests path
  have prices := Switch.critical_prices sharp tests
  let ε := min e b
  have hp : 0 < ε := lt_min ep bp
  have le : ε ≤ e := min_le_left _ _
  have law := disk.limit hη
  have one : ∀ᶠ u : ℝ in atTop, d/2 ≤ u^armExponent * KiwiLean.R398.Arm.diskProb u ∧
      u^armExponent * KiwiLean.R398.Arm.diskProb u ≤ d+1 :=
    ((law.eventually_const_lt (half_lt_self hd)).and (law.eventually_lt_const
      (lt_add_one d))).mono fun _ a => ⟨a.1.le,a.2.le⟩
  obtain ⟨_,_,env⟩ := Pivotal.critical_envelope_from_two_sided_order (half_pos hd) one
  have gate := Nolin.Gates.gate_from_critical_arms prices hc sharp env hp
    (le.trans_lt eh)
  exact ⟨scalar hp le hc hd sharp hη disk prices gate path,
    shape hp (min_le_right _ _) hc hd sharp hη disk prices gate path⟩

#print axioms ranked_from_critical_arms
end KiwiLean.R404.Triangular.Shape
end
