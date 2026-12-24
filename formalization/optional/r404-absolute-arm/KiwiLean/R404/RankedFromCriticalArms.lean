import KiwiLean.R404.ShapeFromCriticalArms
import KiwiLean.R404.GateFromCriticalArms
import KiwiLean.R404.FiveArea
import KiwiLean.R404.StaticAnchor
import KiwiLean.R404.VariableArmWindow
import KiwiLean.R404.Dec24R398AbsoluteDisk

/-! # Joint scalar and shape conclusion using the checked one-arm result

Both conclusions use the same one-time laws and two-sided critical
disk four-arm bounds. The gate comparison follows from first-failure and block estimates.
Rank 16 supplies the one-arm prefactor and power saving on the same site
space. Either a single negative snapshot on integer meshes or the
printed path law supplies the required one-time laws.
-/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open TopologicalSpace GPSQuad Set Filter Function Metric MeasureTheory ProbabilityTheory OrdinaryArms DiskThreshold GPSMarks GPSPlane Clock
open scoped ENNReal NNReal Topology ContDiff BoundedContinuousFunction
attribute [local instance] shapeWeakMeasurable shapeWeakBorel
variable {Z T:Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]

def JointConclusion : Prop :=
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
      (∃ Q : ShapeParameter→ProbabilityMeasure ShapeSpace, ShapeCompanionScope Q)

private theorem ranked_core {c : ℝ} (hc : 0 < c)
    (sharp : PowerOrder (fun R => Clock.weight (Clock.diskExit R)) c)
    (supply : GuardStability → SpatialLaws) : JointConclusion := by
  obtain ⟨d,η,hd,hη,disk⟩ := proved_disk_one_arm
  obtain ⟨e,ep,eh,scalar⟩ := nearCritical_profile_from_critical_arms
  obtain ⟨b,bp,_,shape⟩ := shape_companion_from_critical_arms
  let ε := min e b
  have hp : 0 < ε := lt_min ep bp
  have le : ε ≤ e := min_le_left _ _
  have law := disk.limit hη
  have one : ∀ᶠ u : ℝ in atTop, d/2 ≤ u^armExponent * KiwiLean.R398.Arm.diskProb u ∧
      u^armExponent * KiwiLean.R398.Arm.diskProb u ≤ d+1 :=
    ((law.eventually_const_lt (half_lt_self hd)).and (law.eventually_lt_const
      (lt_add_one d))).mono fun _ a => ⟨a.1.le,a.2.le⟩
  obtain ⟨_,_,env⟩ := Pivotal.critical_envelope_from_two_sided_order (half_pos hd) one
  have prices := Switch.critical_prices sharp (Five.tests_of_sharp hc sharp env)
  have path := supply (guard_stability_of_prices env prices)
  have gate := Nolin.Gates.gate_from_critical_arms prices hc sharp env hp
    (le.trans_lt eh)
  exact ⟨scalar hp le hc hd sharp hη disk prices gate path,
    shape hp (min_le_right _ _) hc hd sharp hη disk prices gate path⟩

theorem ranked_from_spatial_laws {c : ℝ} (hc : 0 < c)
    (sharp : Sharp (fun R => Clock.weight (Clock.diskExit R)) c)
    (path : SpatialLaws) : JointConclusion :=
  ranked_core hc sharp.powerOrder (fun _ => path)

/-- At one strictly negative tilt, an eventual two-sided order estimate for
the critical four-arm probability suffices for both conclusions. -/
theorem ranked_from_bounded_snapshot {c U a : ℝ} {q : ℕ → GPSMarks.Bias} {v : Law}
    (hc : 0 < c) (bounds : ∀ᶠ R : ℝ in atTop,
      c ≤ Clock.weight (Clock.diskExit R) * R^(5/4:ℝ) ∧
      Clock.weight (Clock.diskExit R) * R^(5/4:ℝ) ≤ U)
    (ap : 0 < a) (base : Tendsto (natBiasLaw q) atTop (𝓝 v))
    (raw : Tendsto (fun n : ℕ => ((q n:ℝ)-1/2)*((n+1:ℕ):ℝ)^(3/4:ℝ)) atTop (𝓝 (-a))) :
    JointConclusion := by
  apply ranked_core hc (powerOrder_of_bounds bounds)
  intro stable
  have source : StaticAnchor := ⟨q,v,a,ap,base,raw,stable.zoom ap base raw⟩
  exact source.spatial

/-- One convergent sequence at a strictly negative tilt suffices. -/
theorem ranked_from_negative_snapshot {c a : ℝ} {q : ℕ → GPSMarks.Bias} {v : Law}
    (hc : 0 < c) (sharp : Sharp (fun R => Clock.weight (Clock.diskExit R)) c)
    (ap : 0 < a) (base : Tendsto (natBiasLaw q) atTop (𝓝 v))
    (raw : Tendsto (fun n : ℕ => ((q n:ℝ)-1/2)*((n+1:ℕ):ℝ)^(3/4:ℝ)) atTop (𝓝 (-a))) :
    JointConclusion := by
  apply ranked_core hc sharp.powerOrder
  intro stable
  have source : StaticAnchor := ⟨q,v,a,ap,base,raw,stable.zoom ap base raw⟩
  exact source.spatial

theorem ranked_from_static_anchor {c : ℝ} (hc : 0 < c)
    (sharp : Sharp (fun R => Clock.weight (Clock.diskExit R)) c)
    (source : StaticAnchor) : JointConclusion :=
  ranked_from_spatial_laws hc sharp source.spatial

theorem ranked_from_critical_arms {c : ℝ} {h : Z ≃ₜ Bound} (hc : 0 < c)
    (sharp : Sharp (fun R => Clock.weight (Clock.diskExit R)) c)
    (path : Published98 h (fun n => Clock.weight (Clock.diskExit n)) T) : JointConclusion :=
  ranked_from_spatial_laws hc sharp
    (path.signed_from_circle_clock canonical_boundary_circles hc (canonical_annular_sharp sharp))

#print axioms ranked_from_bounded_snapshot
#print axioms ranked_from_negative_snapshot
#print axioms ranked_from_static_anchor
#print axioms ranked_from_critical_arms
end KiwiLean.R404.Triangular.Shape
end
