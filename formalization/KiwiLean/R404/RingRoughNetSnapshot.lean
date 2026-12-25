import KiwiLean.R404.RingRoughNetStable

/-! The angular branch of this criterion involves only unpainted
paths. All paint assignments for the snapshot branch concern
macroscopic deterministic squares and the integer mesh sequence. -/

noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill DiskThreshold GPSBoundary
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

def CriticalNetReadout {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (test : (ℕ → Ω → Config) → Prop) : Prop :=
  ∀ (R : ℕ → ℝ) (rp : ∀ n, 0 < R n), Tendsto R atTop atTop →
    ∃ (G : ℕ → Ω → Config) (Z : Ω → Bound),
      (∀ n, MeasurePreserving (G n) μ (siteLaw critical)) ∧ Measurable Z ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => boundaryFullEncode (R n) (rp n) (G n ω)) atTop (𝓝 (Z ω))) ∧
      (∀ ρ η : ℝ, 0 < η → 2*η < ρ →
        ∃ U : Set Bound, MeasurableSet U ∧
          (∀ᵐ ω ∂μ, Z ω ∈ U → ∀ᶠ n in atTop, G n ω ∈ centeredArmRead (R n) ρ η) ∧
          ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
            (siteLaw critical).real (centeredArmRead (R n) ρ η) ≤ (μ.map Z).real U + ε) ∧
      (∀ n i, cleanSquare n i → ∀ T : Fin 3 → Set ℂ, (∀ j, T j ⊆ panelNet n) →
        ∀ j, eventCauchy μ (fun k => G k ⁻¹' netSignal n i T j (R k))) ∧
      (R = meshRadius → test G)

theorem net_of_readout {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {test : (ℕ → Ω → Config) → Prop} (input : CriticalNetReadout μ test) : NetReads μ := by
  intro R rp inf
  obtain ⟨G,Z,law,ms,_,arms,panels,_⟩ := input R rp inf
  refine ⟨G,law,?_,panels⟩
  intro ρ η ip thin
  obtain ⟨U,um,lower,cap⟩ := arms ρ η ip thin
  have zero : shiftConfig (0:Site) = id := by funext ω x; simp [shiftConfig]
  have eq (n : ℕ) : centeredArmRead (R n) ρ η = faceDisk (ρ*R n) ⌊η*R n⌋₊ :=
    Set.ext (fixed_physical_annulus (rp n) ip.le)
  have read : placedFace G R (fun _ => 0) ρ η =
      fun n => G n ⁻¹' centeredArmRead (R n) ρ η := by
    funext n
    rw [placedFace,zero,Set.preimage_id,eq]
  rw [read]
  have meas (n : ℕ) : MeasurableSet (centeredArmRead (R n) ρ η) := by
    rw [eq]; exact face_measurable ..
  apply eventCauchy_of_read_limit μ _ (Z ⁻¹' U)
  apply read_from_lower_and_scalar μ _ _ (fun n => (law n).measurable (meas n)) (ms um) lower
  intro ε ep
  filter_upwards [cap ε ep] with n price
  rw [(law n).measureReal_preimage (meas n).nullMeasurableSet]
  have pin : MeasurePreserving Z μ (μ.map Z) := ⟨ms,rfl⟩
  rw [pin.measureReal_preimage um.nullMeasurableSet]
  exact price

theorem ranked_reads_of_net [TopologicalSpace.MetrizableSpace Bound]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (charts : DomainCharts)
    (input : CriticalNetReadout μ (fun G => ∃ᶠ e in 𝓝[>] (0:ℝ), SeparateGateReads μ G e)) :
    (∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/10000 ∧ Stable (ringExperiment ρ)) ∧
    ∃ᶠ e in 𝓝[>] (0:ℝ), RingTests e := by
  obtain ⟨G,Z,law,ms,conv,arms,_,gate⟩ := input meshRadius mesh_pos mesh_big
  refine ⟨stable_of_net charts (net_of_readout input),?_⟩
  refine ((gate rfl).and_eventually self_mem_nhdsWithin).mono ?_
  exact fun _ h => rings_of_separate_plates μ charts G law Z ms conv arms h.2
    (plates_of_separate_gates μ charts G law h.1)

theorem snapshot_of_net [TopologicalSpace.MetrizableSpace Bound]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (charts : DomainCharts)
    (input : CriticalNetReadout μ (fun G => ∃ᶠ e in 𝓝[>] (0:ℝ), SeparateGateReads μ G e)) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) := by
  obtain ⟨⟨ρ,rp,rs,stable⟩,rings⟩ := ranked_reads_of_net charts input
  exact snapshot_of_ring_tests charts rp rs stable rings

#print axioms ranked_reads_of_net
#print axioms snapshot_of_net
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
