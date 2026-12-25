import KiwiLean.R404.RingRoughGateSpan

/-! # Reduction to separate path observations

The critical coupling now needs only the centred fixed-arm estimate
and individual path tests. No joint tests, component counts, or
microscopic centre bits need to be identified on the coupling. -/

noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill DiskThreshold GPSBoundary
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

def SeparateGateReads {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : ℕ → Ω → Config) (e : ℝ) : Prop :=
  ∀ S : Finset Index, ∃ᶠ γ in 𝓝[>] (0:ℝ), ∀ (B : Finset Site) (k : ℕ),
    ∀ t u : ℚ, 0 < t → t < u → u < 1 → ∀ᵐ y : Tuple k, Function.Injective y →
      ∃ a : ℝ, 0 < a ∧ 3*a ≤ e ∧ (Pairwise fun i j => 7*a < γ*dist (y i) (y j)) ∧
        ∃ᶠ δ in 𝓝[>] (0:ℝ), ∃ p ∈ Icc (t:ℝ) (u:ℝ),
          (∀ σ, ∀ i ∈ S, eventCauchy μ (fun n => G n ⁻¹' singleGuard γ δ p B y σ i n)) ∧
          ∀ σ j, ∀ᶠ m in atTop, ∀ idx,
            eventCauchy μ (fun n => G n ⁻¹' gateSignal e γ δ a y σ j m idx n)

theorem plates_of_separate_gates {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (charts : DomainCharts) (G : ℕ → Ω → Config)
    (law : ∀ n, MeasurePreserving (G n) μ (siteLaw critical)) {e : ℝ}
    (input : SeparateGateReads μ G e) : SeparatePlateReads μ G e := by
  intro S
  refine ((input S).and_eventually self_mem_nhdsWithin).mono ?_
  rintro γ ⟨test,gp⟩ B k t u tp tu u1
  filter_upwards [test B k t u tp tu u1] with y observe
  intro inj
  obtain ⟨a,ap,ae,apart,tests⟩ := observe inj
  have good : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ ≤ a/2 :=
    (show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and
      ((ge_mem_nhds (half_pos ap)).filter_mono nhdsWithin_le_nhds)
  refine (tests.and_eventually good).mono ?_
  rintro δ ⟨⟨p,mid,pad,gate⟩,dp,small⟩
  exact ⟨p,mid,pad,fun σ j => span_of_gates μ charts G law gp ap ae small dp apart (gate σ j)⟩

def CriticalGateReadout {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) : Prop :=
  ∀ (R : ℕ → ℝ) (rp : ∀ n, 0 < R n), Tendsto R atTop atTop →
    ∃ (G : ℕ → Ω → Config) (Z : Ω → Bound),
      (∀ n, MeasurePreserving (G n) μ (siteLaw critical)) ∧ Measurable Z ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => boundaryFullEncode (R n) (rp n) (G n ω)) atTop (𝓝 (Z ω))) ∧
      (∀ ρ η : ℝ, 0 < η → 2*η < ρ →
        ∃ U : Set Bound, MeasurableSet U ∧
          (∀ᵐ ω ∂μ, Z ω ∈ U → ∀ᶠ n in atTop, G n ω ∈ centeredArmRead (R n) ρ η) ∧
          ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
            (siteLaw critical).real (centeredArmRead (R n) ρ η) ≤ (μ.map Z).real U + ε) ∧
      (∀ n i : ℕ, ∀ T : Fin 3 → Set ℂ, (∀ j, T j ⊆ panelNet n) →
        ∀ b : Bool, eventCauchy μ (fun k => G k ⁻¹' physicalPath (panelStep i) (panelStep n) T b (R k))) ∧
      (R = meshRadius → ∃ᶠ e in 𝓝[>] (0:ℝ), SeparateGateReads μ G e)

theorem ranked_reads_of_gate_coupling [TopologicalSpace.MetrizableSpace Bound]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (charts : DomainCharts) (input : CriticalGateReadout μ) :
    (∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/10000 ∧ Stable (ringExperiment ρ)) ∧
    ∃ᶠ e in 𝓝[>] (0:ℝ), RingTests e := by
  apply ranked_reads_of_coupling charts (μ:=μ)
  intro R rp inf
  obtain ⟨G,Z,law,ms,conv,arms,panels,tests⟩ := input R rp inf
  exact ⟨G,Z,law,ms,conv,arms,panels,fun eq => (tests eq).mono
    fun _ gates => plates_of_separate_gates μ charts G law gates⟩

theorem snapshot_of_gate_coupling [TopologicalSpace.MetrizableSpace Bound]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (charts : DomainCharts) (input : CriticalGateReadout μ) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) := by
  obtain ⟨⟨ρ,rp,rs,stable⟩,rings⟩ := ranked_reads_of_gate_coupling charts input
  exact snapshot_of_ring_tests charts rp rs stable rings

#print axioms ranked_reads_of_gate_coupling
#print axioms snapshot_of_gate_coupling
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
