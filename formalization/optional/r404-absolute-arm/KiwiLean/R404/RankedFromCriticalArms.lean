import KiwiLean.R404.ShapeFromCriticalArms
import KiwiLean.R404.GateCriticalLower
import KiwiLean.R404.Dec24R398AbsoluteDisk

/-! # Joint scalar and shape conclusion using the checked one-arm result

Both applications use the same printed law, same critical limits and
same signed derivative comparison. The one-arm prefactor and power saving are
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
    ∃ e : ℝ, 0 < e ∧ e < 1/2 ∧
    ∀ {ε c : ℝ} {h : Z ≃ₜ Bound}, 0 < ε → ε ≤ e → 0 < c →
    Sharp (fun R => Clock.weight (Clock.diskExit R)) c →
    ArmMenger.CriticalPaperLimits ArmMenger.centerDisk → Nolin.Gates.SignedComparison ε →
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
  refine ⟨min e b,lt_min ep bp,(min_le_left e b).trans_lt eh,?_⟩
  intro ε c h hp le hc sharp paper cap path
  have gate := Nolin.Gates.gate_of_signed_comparison ArmMenger.centerDisk_masks paper hc sharp cap
  exact ⟨scalar hp (le.trans (min_le_left _ _)) hc hd sharp hη disk paper gate path,
    shape hp (le.trans (min_le_right _ _)) hc hd sharp hη disk paper gate path⟩

#print axioms ranked_from_critical_arms
end KiwiLean.R404.Triangular.Shape
end
