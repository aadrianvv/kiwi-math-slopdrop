import KiwiLean.R404.RingRoughBarePrice

/-! No deterministic paint occurs in either the angular or the
spanning-component input. Every unpainted shell signal is a single
positive two-terminal path in one colour. Only the padded guard is
still read on a filled configuration. -/

noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill DiskThreshold GPSBoundary
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

def SeparateShellReads {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : ℕ → Ω → Config) (e : ℝ) : Prop :=
  ∀ Z : Set ℝ, Z.Countable → ∀ S : Finset Index,
    ∃ᶠ γ in 𝓝[>] (0:ℝ), γ ∉ Z ∧ ∀ (B : Finset Site) (k : ℕ),
      ∀ t u : ℚ, 0 < t → t < u → u < 1 → ∀ᵐ y : Tuple k, Function.Injective y →
        ∃ a : ℝ, 0 < a ∧ 3*a ≤ e ∧ (Pairwise fun i j => 7*a < γ*dist (y i) (y j)) ∧
          ∃ᶠ δ in 𝓝[>] (0:ℝ), ∃ p ∈ Icc (t:ℝ) (u:ℝ),
            (∀ σ, ∀ i ∈ S, eventCauchy μ (fun n => G n ⁻¹' singleGuard γ δ p B y σ i n)) ∧
            ∀ j, ∀ᶠ m in atTop, ∀ idx pair,
              eventCauchy μ (fun n => G n ⁻¹' shellSignal e γ δ a y j m idx pair n)

theorem gates_of_shells {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : ℕ → Ω → Config} {e : ℝ} (ep : 0 < e)
    (input : SeparateShellReads μ G e) : SeparateGateReads μ G e := by
  obtain ⟨Z,ct,uniform⟩ := clear_scales ep
  intro S
  refine ((input Z ct S).and_eventually self_mem_nhdsWithin).mono ?_
  rintro γ ⟨⟨out,test⟩,gp⟩ B k t u tp tu u1
  filter_upwards [test B k t u tp tu u1,uniform γ out gp k] with y observe clear
  intro inj
  obtain ⟨a,ap,ae,apart,tests⟩ := observe inj
  refine ⟨a,ap,ae,apart,?_⟩
  refine (tests.and_eventually (clear a ap ae apart)).mono ?_
  rintro δ ⟨⟨p,mid,pad,shell⟩,good⟩
  refine ⟨p,mid,pad,?_⟩
  intro σ j
  filter_upwards [shell j,eventually_ge_atTop (4:ℕ)] with m read big
  exact fun idx => gate_of_shell μ (G:=G) (good m big) (j:=j) (idx:=idx) (read idx) σ

theorem ranked_reads_of_shells [TopologicalSpace.MetrizableSpace Bound]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (charts : DomainCharts)
    (input : CriticalNetReadout μ (fun G => ∃ᶠ e in 𝓝[>] (0:ℝ), SeparateShellReads μ G e)) :
    (∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/10000 ∧ Stable (ringExperiment ρ)) ∧
    ∃ᶠ e in 𝓝[>] (0:ℝ), RingTests e := by
  apply ranked_reads_of_net charts (μ:=μ)
  intro R rp inf
  obtain ⟨G,Z,law,ms,conv,arms,panels,tests⟩ := input R rp inf
  exact ⟨G,Z,law,ms,conv,arms,panels,fun eq => ((tests eq).and_eventually self_mem_nhdsWithin).mono
    fun _ gates => gates_of_shells gates.2 gates.1⟩

theorem snapshot_of_shells [TopologicalSpace.MetrizableSpace Bound]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (charts : DomainCharts)
    (input : CriticalNetReadout μ (fun G => ∃ᶠ e in 𝓝[>] (0:ℝ), SeparateShellReads μ G e)) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) := by
  obtain ⟨⟨ρ,rp,rs,stable⟩,rings⟩ := ranked_reads_of_shells charts input
  exact snapshot_of_ring_tests charts rp rs stable rings

#print axioms ranked_reads_of_shells
#print axioms snapshot_of_shells
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
