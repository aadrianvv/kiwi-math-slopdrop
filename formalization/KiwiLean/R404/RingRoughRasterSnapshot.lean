import KiwiLean.R404.RingRoughRasterPrice

/-! # A common coupling criterion using only unpainted path tests

The face input is the centred lower witness and scalar upper price.
Every other observation is a single positive path in the original
critical configuration. The observations for the two ranked tests
use finite physical nets, punctured shells, and fixed rasters placed
between two prescribed paddings. Neither paint nor coarse recolouring
occurs in these path events. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill DiskThreshold GPSBoundary
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

def chosenRaster (S : Finset Index) (t u : ℚ) (tp : 0 < t) (tu : t < u) (u1 : u < 1) :=
  (bracket_exists S (by exact_mod_cast tp : (0:ℝ) < t) (by exact_mod_cast tu : (t:ℝ) < u)
    (by exact_mod_cast u1)).choose

def SeparatePathReads {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : ℕ → Ω → Config) (e : ℝ) : Prop :=
  ∀ Z : Set ℝ, Z.Countable → ∀ S : Finset Index,
    ∃ᶠ γ in 𝓝[>] (0:ℝ), γ ∉ Z ∧ ∀ (B : Finset Site) (k : ℕ),
      ∀ (t u : ℚ) (tp : 0 < t) (tu : t < u) (u1 : u < 1), ∀ᵐ y : Tuple k, Function.Injective y →
        ∃ a : ℝ, 0 < a ∧ 3*a ≤ e ∧ (Pairwise fun i j => 7*a < γ*dist (y i) (y j)) ∧
          ∃ᶠ δ in 𝓝[>] (0:ℝ),
            (∀ i pair, eventCauchy μ (fun n => G n ⁻¹'
              rasterSignal γ δ B y (chosenRaster S t u tp tu u1 i) pair n)) ∧
            ∀ j, ∀ᶠ m in atTop, ∀ idx pair,
              eventCauchy μ (fun n => G n ⁻¹' shellSignal e γ δ a y j m idx pair n)

theorem rings_of_paths [TopologicalSpace.MetrizableSpace Bound]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (charts : DomainCharts) (G : ℕ → Ω → Config)
    (law : ∀ n, MeasurePreserving (G n) μ (siteLaw critical))
    (Z : Ω → Bound) (ms : Measurable Z)
    (conv : ∀ᵐ ω ∂μ, Tendsto (fun n => boundaryFullEncode (meshRadius n) (mesh_pos n) (G n ω))
      atTop (𝓝 (Z ω)))
    (arms : ∀ ρ η : ℝ, 0 < η → 2*η < ρ →
      ∃ U : Set Bound, MeasurableSet U ∧
        (∀ᵐ ω ∂μ, Z ω ∈ U → ∀ᶠ n in atTop, G n ω ∈ centeredArmRead (meshRadius n) ρ η) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
          (siteLaw critical).real (centeredArmRead (meshRadius n) ρ η) ≤ (μ.map Z).real U + ε)
    {e : ℝ} (ep : 0 < e) (input : SeparatePathReads μ G e) : RingTests e := by
  obtain ⟨bad,ct,uniform⟩ := clear_scales ep
  intro S
  refine ((input bad ct S).and_eventually self_mem_nhdsWithin).mono ?_
  rintro γ ⟨⟨out,test⟩,gp⟩ B k t u tp tu u1
  have pos : 0 < γ := gp
  let T := chosenRaster S t u tp tu u1
  have br : Bracket S t u T := (bracket_exists S (by exact_mod_cast tp : (0:ℝ) < t)
    (by exact_mod_cast tu : (t:ℝ) < u) (by exact_mod_cast u1)).choose_spec
  filter_upwards [test B k t u tp tu u1,uniform γ out pos k,
    ae_all_iff.mpr (fun i => raster_clear pos B k (T i))] with y observe clear pixel
  intro inj
  obtain ⟨ρ,rp,rs,apart,origin⟩ := ranked_conditioning_from_open_arm_prices μ charts G law
    meshRadius mesh_pos mesh_big Z ms conv arms ep pos y inj
  obtain ⟨a,ap,ae,away,tests⟩ := observe inj
  refine ⟨ρ,rp,rs.le,apart,?_⟩
  intro ε hp
  have ready : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < a/2 ∧
      (∀ m : ℕ, 4 ≤ m → shellsClear e γ δ a y m) ∧ ∀ i, rasterClear γ δ B y (T i) :=
    (show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and
      (((eventually_lt_nhds (half_pos ap)).filter_mono nhdsWithin_le_nhds).and
        ((clear a ap ae away).and (eventually_all.mpr fun i => pixel i inj)))
  refine (tests.and_eventually ready).mono ?_
  rintro δ ⟨⟨read,shell⟩,dp,small,good,fixed⟩
  have span (σ : Fin k → Bool) (j : Fin k) :
      eventCauchy μ (fun n => G n ⁻¹' singleSpan e γ δ y σ j n) := by
    refine span_of_gates μ charts G law pos ap ae small.le dp away ?_
    filter_upwards [shell j,eventually_ge_atTop (4:ℕ)] with m gates big
    exact fun idx => gate_of_shell μ (G:=G) (good m big) (j:=j) (idx:=idx) (gates idx) σ
  refine origin.mono ?_
  rintro η ⟨_,_,cond,floor⟩
  exact raster_compare μ G law hp br pos rp apart cond floor fixed read span

theorem ranked_reads_of_paths [TopologicalSpace.MetrizableSpace Bound]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (charts : DomainCharts)
    (input : CriticalNetReadout μ (fun G => ∃ᶠ e in 𝓝[>] (0:ℝ), SeparatePathReads μ G e)) :
    (∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/10000 ∧ Stable (ringExperiment ρ)) ∧
    ∃ᶠ e in 𝓝[>] (0:ℝ), RingTests e := by
  obtain ⟨G,Z,law,ms,conv,arms,_,paths⟩ := input meshRadius mesh_pos mesh_big
  refine ⟨stable_of_net charts (net_of_readout input),?_⟩
  refine ((paths rfl).and_eventually self_mem_nhdsWithin).mono ?_
  exact fun _ h => rings_of_paths μ charts G law Z ms conv arms h.2 h.1

theorem snapshot_of_unpainted_paths [TopologicalSpace.MetrizableSpace Bound]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (charts : DomainCharts)
    (input : CriticalNetReadout μ (fun G => ∃ᶠ e in 𝓝[>] (0:ℝ), SeparatePathReads μ G e)) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) := by
  obtain ⟨⟨ρ,rp,rs,stable⟩,rings⟩ := ranked_reads_of_paths charts input
  exact snapshot_of_ring_tests charts rp rs stable rings

#print axioms ranked_reads_of_paths
#print axioms snapshot_of_unpainted_paths
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
