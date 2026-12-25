import KiwiLean.R404.RingRoughAtlasStable

/-! # Ranked snapshot from two-terminal paths with axial walls

The arbitrary real mesh coupling uses only a countable family of
single paths. The snapshot coupling also observes paths at moving
marks, almost everywhere with respect to the mark integral. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

def FlatSnapshotReads {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) : Prop :=
  ∃ G : ℕ → Ω → Config, (∀ n, MeasurePreserving (G n) μ (siteLaw critical)) ∧
    (∀ γ : ℝ, 0 < γ → ∀ k : ℕ, ∀ᵐ y : Tuple k, ∀ j : Fin k,
      Rim.PortalReads μ G meshRadius (fun n => points γ n y j)) ∧
    ∃ᶠ e in 𝓝[>] (0:ℝ), SeparatePathReads μ G e

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure Ω'} [IsFiniteMeasure ν]

theorem ranked_reads_of_axial_paths (charts : DomainCharts)
    (angular : FlatAngularReads μ) (paths : FlatSnapshotReads ν) :
    (∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/10000 ∧ Stable (ringExperiment ρ)) ∧
    ∃ᶠ e in 𝓝[>] (0:ℝ), RingTests e := by
  obtain ⟨G,law,ports,tests⟩ := paths
  refine ⟨stable_of_axial_paths charts angular,?_⟩
  refine (tests.and_eventually self_mem_nhdsWithin).mono ?_
  rintro e ⟨test,ep⟩
  refine rings_of_separate_paths ν charts (angular.prices charts) G law ?_ ep test
  intro γ gp k
  filter_upwards [ports γ gp k] with y pass
  exact fun j => compare_portals charts law mesh_big (pass j)

theorem snapshot_of_axial_paths (charts : DomainCharts)
    (angular : FlatAngularReads μ) (paths : FlatSnapshotReads ν) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) := by
  obtain ⟨⟨ρ,rp,rs,stable⟩,rings⟩ := ranked_reads_of_axial_paths charts angular paths
  exact snapshot_of_ring_tests charts rp rs stable rings

#print axioms ranked_reads_of_axial_paths
#print axioms snapshot_of_axial_paths
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
