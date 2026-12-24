import KiwiLean.R404.Dec24NearCriticalProfileFromPublishedPlane
import KiwiLean.R404.NolinProfileInputs

/-! The ranked near-critical profile with a single sufficiently small
square threshold. Its four-word comparison is used before the first
failure. The strip estimates, one-word comparison and exponential
rectangle tail are consequences of the displayed inputs. -/

noncomputable section
namespace KiwiLean.R404.Triangular
open TopologicalSpace GPSQuad Set Filter Function Metric MeasureTheory ProbabilityTheory
open OrdinaryArms DiskThreshold GPSMarks GPSPlane Clock
open scoped ENNReal NNReal Topology ContDiff
variable [MetrizableSpace SepBound]
local instance fixedWordSepMetric : MetricSpace SepBound := TopologicalSpace.metrizableSpaceMetric SepBound
variable {T : Type*} [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]

theorem nearCritical_profile_from_fixed_words :
    ∃ e : ℝ, 0 < e ∧ e < 1/2 ∧
    ∀ {ε ρ G c d C η A β : ℝ} {D : ℝ → Set Site} {free : Bool}, 0 < ε → ε ≤ e →
    PublishedUpperProduct ε ρ G free → 0 < G → 0 < ρ → 0 < c → 0 < d →
    (∀ᶠ R in atTop, BoundaryCircle (D R) R C) →
    Sharp (fun R => annularWeight (D R)) c →
    0 < η → KiwiLean.R398.Arm.DiskPrefactor d η →
    FixedCircleFourUpper D C → PrintedNolinFour ε →
    PublishedBoundaryPath separatedToRaw literalSource (fun n => Clock.weight (Clock.diskExit n)) T →
    PublishedSixWordsAtOrigin ε free → 0 ≤ A → 0 < β →
    (∀ a : ℝ, 0 < a → a < 1 → ∀ᶠ R : ℝ in atTop,
      (siteLaw KiwiLean.R398.Arm.critical).real (mixedRound R (scaledEquilateral R 0) a 1) ≤ A*a^(2+β)) →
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
  obtain ⟨e,pe,he,inputs⟩ := RectangleBlock.profile_inputs_from_four
  refine ⟨e,pe,he,?_⟩
  intro ε ρ G c d C η A β D free ep le upper Gp rp cp dp circles sharp4 ηp disk mixed src
    path words A0 βp unit
  obtain ⟨family,decay,one⟩ := inputs ep le upper Gp rp cp dp circles sharp4 (disk.limit ηp) mixed src
  exact nearCritical_profile_from_published_plane ep (le.trans_lt he) family upper Gp
    decay (Real.exp_pos _) (by norm_num) rp one cp dp circles sharp4 ηp disk mixed src path
    words A0 βp unit

#print axioms nearCritical_profile_from_fixed_words
end KiwiLean.R404.Triangular
