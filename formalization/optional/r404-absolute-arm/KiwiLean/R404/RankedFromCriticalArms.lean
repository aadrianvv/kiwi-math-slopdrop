import KiwiLean.R404.ShapeFromCriticalArms
import KiwiLean.R404.GateFromCriticalArms
import KiwiLean.R404.FiveArea
import KiwiLean.R404.StaticAnchor
import KiwiLean.R404.VariableArmWindow
import KiwiLean.R404.Dec24R398AbsoluteDisk
import KiwiLean.R404.PivotalDiskOrder
import KiwiLean.R404.SnapshotTests
import KiwiLean.R404.CutoffSnapshot
import KiwiLean.R404.CutoffCellSum
import KiwiLean.R404.CutoffLaplaceLimit
import KiwiLean.R404.MomentSnapshot
import KiwiLean.R404.MomentFixed
import KiwiLean.R404.FillLimit
import KiwiLean.R404.AmplitudeLimit
import KiwiLean.R404.AmplitudePainted
import KiwiLean.R404.AmplitudeCounted
import KiwiLean.R404.AmplitudeAnnularTests

/-! # Joint scalar and shape conclusion using the checked one-arm result

The two-sided critical four-arm bound follows from the marked
pivotal comparison. Rank 16 supplies the one-arm prefactor and
power saving on the same site space. A single weak limit at a
negative tilt on integer meshes suffices for both conclusions.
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

/-- The two-sided estimate uses the same charts as the proved one-arm result. -/
theorem proved_disk_four_arms :
    ∃ c U : ℝ, 0 < c ∧ 0 < U ∧ ∀ᶠ R : ℝ in atTop,
      c ≤ Clock.weight (Clock.diskExit R) * R^(5/4:ℝ) ∧
      Clock.weight (Clock.diskExit R) * R^(5/4:ℝ) ≤ U := by
  have charts := KiwiLean.R398.Arm.Transform.Stop.Peel.domainCharts
  obtain ⟨c,cp,lo⟩ := PivotalAngle.disk_lower charts
  obtain ⟨U,up,hi⟩ := PivotalAngle.disk_upper charts
  exact ⟨c,U,cp,up,lo.and hi⟩

/-- A convergent sequence at a strictly negative tilt on integer meshes
suffices without any additional arm estimates. -/
theorem ranked_from_snapshot {a : ℝ} {q : ℕ → GPSMarks.Bias} {v : Law}
    (ap : 0 < a) (base : Tendsto (natBiasLaw q) atTop (𝓝 v))
    (raw : Tendsto (fun n : ℕ => ((q n:ℝ)-1/2)*((n+1:ℕ):ℝ)^(3/4:ℝ)) atTop (𝓝 (-a))) :
    JointConclusion := by
  obtain ⟨c,U,hc,_,bounds⟩ := proved_disk_four_arms
  exact ranked_from_bounded_snapshot hc bounds ap base raw

/-- In particular, one can take the explicit bias with tilt −1. -/
theorem ranked_from_one_limit {v : Law}
    (base : Tendsto (nearState (-1)) atTop (𝓝 v)) : JointConclusion := by
  let q := fun n => nearCriticalProbability (-1) (meshRadius n)
  have eq : natBiasLaw q = nearState (-1) := by
    funext n
    simp [q,natBiasLaw,nearState,meshRadius]
  rw [← eq] at base
  apply ranked_from_snapshot zero_lt_one base
  simpa only [q,meshRadius,Nat.cast_add,Nat.cast_one] using fixed_raw (-1) mesh_pos mesh_big

/-- The remaining comparisons can be stated using only individual
probabilities of finite intersections of lattice crossing events. -/
theorem ranked_from_finite_tests
    (tests : ∀ S : Finset Snapshot.Index, ∀ t u : ℚ, 0 < t → t < u → u < 1 →
      limsup (Snapshot.probability (-1) S t) atTop ≤
        liminf (Snapshot.probability (-1) S u) atTop) :
    JointConclusion := by
  obtain ⟨_,lim⟩ := (Snapshot.snapshot_iff (-1)).mpr tests
  exact ranked_from_one_limit lim

/-- An alternative criterion involving only the critical site law.
The cutoff is taken arbitrarily small after the mesh limit. -/
theorem ranked_from_critical_tests
    (input : ∃ᶠ e in 𝓝[>] (0:ℝ), Cutoff.CriticalTests e) :
    JointConclusion := by
  obtain ⟨c,U,hc,_,bounds⟩ := proved_disk_four_arms
  obtain ⟨v,hv⟩ := Cutoff.snapshot_of_critical hc (powerOrder_of_bounds bounds) input
  exact ranked_from_one_limit hv

/-- At a fixed cell size the family of masks has cardinality
independent of the lattice mesh. -/
theorem ranked_from_cell_tests
    (input : ∃ᶠ e in 𝓝[>] (0:ℝ), Cutoff.CellTests e) :
    JointConclusion := by
  obtain ⟨c,U,hc,_,bounds⟩ := proved_disk_four_arms
  obtain ⟨v,hv⟩ := Cutoff.snapshot_of_cells hc (powerOrder_of_bounds bounds) input
  exact ranked_from_one_limit hv

/-- Each test uses only one count of critical important sites,
a deterministic mask and a Laplace weight. -/
theorem ranked_from_laplace_tests
    (input : ∃ᶠ e in 𝓝[>] (0:ℝ), Cutoff.LaplaceTests e) :
    JointConclusion := by
  obtain ⟨c,U,hc,_,bounds⟩ := proved_disk_four_arms
  obtain ⟨v,hv⟩ := Cutoff.snapshot_of_laplace hc (powerOrder_of_bounds bounds) input
  exact ranked_from_one_limit hv

/-- The critical tests can exclude repeated sites and near collisions
between the sites appearing in each moment. -/
theorem ranked_from_separated_tests
    (input : ∃ᶠ e in 𝓝[>] (0:ℝ), Cutoff.Moment.SeparatedTests e) :
    JointConclusion := by
  obtain ⟨c,U,hc,_,bounds⟩ := proved_disk_four_arms
  obtain ⟨v,hv⟩ := Cutoff.Moment.snapshot_of_separated hc (powerOrder_of_bounds bounds) input
  exact ranked_from_one_limit hv

/-- It suffices to compare the rescaled critical probabilities at
almost every fixed tuple of distinct macroscopic positions. -/
theorem ranked_from_fixed_tests
    (input : ∃ᶠ e in 𝓝[>] (0:ℝ), Cutoff.Moment.FixedTests e) :
    JointConclusion := by
  obtain ⟨c,U,hc,_,bounds⟩ := proved_disk_four_arms
  obtain ⟨v,hv⟩ := Cutoff.Moment.snapshot_of_fixed hc (powerOrder_of_bounds bounds) input
  exact ranked_from_one_limit hv

/-- If the normalized four-arm probability has a positive limit,
the comparison tests can be taken on disks with positive macroscopic
inner radii. All crossing charts come from the checked provider. -/
theorem ranked_from_open_disks {c : ℝ} (hc : 0 < c)
    (sharp : Sharp (fun R => Clock.weight (Clock.diskExit R)) c)
    (input : ∃ᶠ e in 𝓝[>] (0:ℝ), Cutoff.Moment.OpenDiskTests e) :
    JointConclusion := by
  obtain ⟨v,hv⟩ := Cutoff.Moment.snapshot_of_open_disks hc sharp
    KiwiLean.R398.Arm.Transform.Stop.Peel.domainCharts input
  exact ranked_from_one_limit hv

/-- Both remaining comparisons take place at positive macroscopic
radii. Stability of the angular tests supplies the four-arm limit. -/
theorem ranked_from_angular_tests {ρ : ℝ} (pos : 0 < ρ) (small : ρ ≤ 1/10000)
    (angular : PivotalAngle.Amplitude.Stable (PivotalAngle.Amplitude.angularTest ρ))
    (input : ∃ᶠ e in 𝓝[>] (0:ℝ), Cutoff.Moment.OpenDiskTests e) :
    JointConclusion := by
  obtain ⟨v,hv⟩ := Cutoff.Moment.snapshot_of_angular_tests
    KiwiLean.R398.Arm.Transform.Stop.Peel.domainCharts pos small angular input
  exact ranked_from_one_limit hv

open PivotalAngle.Amplitude in
/-- Compare ordinary crossings with prescribed colors in squares.
The two inputs concern only critical configurations. -/
theorem ranked_from_square_tests {ρ : ℝ} (pos : 0 < ρ) (small : ρ ≤ 1/10000)
    (angular : Stable (experiment switched ρ))
    (input : ∃ᶠ e in 𝓝[>] (0:ℝ), Cutoff.Moment.PaintedTests e) :
    JointConclusion := by
  obtain ⟨v,hv⟩ := Cutoff.Moment.snapshot_of_square_tests
    KiwiLean.R398.Arm.Transform.Stop.Peel.domainCharts pos small angular input
  exact ranked_from_one_limit hv

open PivotalAngle.Amplitude in
/-- Count components spanning pairs of rims outside the conditioning
annuli. The marked test uses a square with its two possible colors. -/
theorem ranked_from_component_tests {ρ : ℝ} (pos : 0 < ρ) (small : ρ ≤ 1/10000)
    (angular : Stable (experiment switched ρ))
    (input : ∃ᶠ e in 𝓝[>] (0:ℝ), Cutoff.Moment.CountTests e) :
    JointConclusion := by
  obtain ⟨v,hv⟩ := Cutoff.Moment.snapshot_of_component_tests
    KiwiLean.R398.Arm.Transform.Stop.Peel.domainCharts pos small angular input
  exact ranked_from_one_limit hv

open PivotalAngle.Amplitude in
/-- Both comparisons now use ordinary alternating annular paths for
conditioning. No limit of microscopic arm probabilities is assumed. -/
theorem ranked_from_ring_tests {ρ : ℝ} (pos : 0 < ρ) (small : ρ ≤ 1/10000)
    (angular : Stable (ringExperiment ρ))
    (input : ∃ᶠ e in 𝓝[>] (0:ℝ), Cutoff.Moment.RingTests e) :
    JointConclusion := by
  obtain ⟨v,hv⟩ := Cutoff.Moment.snapshot_of_ring_tests
    KiwiLean.R398.Arm.Transform.Stop.Peel.domainCharts pos small angular input
  exact ranked_from_one_limit hv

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

#print axioms proved_disk_four_arms
#print axioms ranked_from_snapshot
#print axioms ranked_from_one_limit
#print axioms ranked_from_finite_tests
#print axioms ranked_from_critical_tests
#print axioms ranked_from_cell_tests
#print axioms ranked_from_laplace_tests
#print axioms ranked_from_separated_tests
#print axioms ranked_from_fixed_tests
#print axioms ranked_from_open_disks
#print axioms ranked_from_angular_tests
#print axioms ranked_from_square_tests
#print axioms ranked_from_component_tests
#print axioms ranked_from_ring_tests
#print axioms ranked_from_bounded_snapshot
#print axioms ranked_from_negative_snapshot
#print axioms ranked_from_static_anchor
#print axioms ranked_from_critical_arms
end KiwiLean.R404.Triangular.Shape
end
