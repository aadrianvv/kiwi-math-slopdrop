import KiwiLean.R404.RingRoughPlateTests

/-! # A single coupling criterion for both ranked comparisons

For each diverging mesh sequence the coupling can be chosen anew.
Fixed face arms use a lower witness and a scalar upper price. Each
net panel, painted padded crossing and individual spanning-component
indicator is tested separately. The last two kinds of tests are
needed only on the integer meshes of the negative snapshot. -/

noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill DiskThreshold GPSBoundary
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom Seam.Arms PivotalAngle.Amplitude
open scoped Topology Classical

def CriticalPanelReadout {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) : Prop :=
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
      (R = meshRadius → ∃ᶠ e in 𝓝[>] (0:ℝ), SeparatePlateReads μ G e)

theorem panels_of_readout {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (input : CriticalPanelReadout μ) : CoupledPanelReads μ := by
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

theorem ranked_reads_of_coupling [TopologicalSpace.MetrizableSpace Bound]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (charts : DomainCharts) (input : CriticalPanelReadout μ) :
    (∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/10000 ∧ Stable (ringExperiment ρ)) ∧
    ∃ᶠ e in 𝓝[>] (0:ℝ), RingTests e := by
  obtain ⟨G,Z,law,ms,conv,arms,_,plate⟩ := input meshRadius mesh_pos mesh_big
  refine ⟨stable_of_coupled_panels charts (panels_of_readout input),?_⟩
  refine ((plate rfl).and_eventually self_mem_nhdsWithin).mono ?_
  exact fun _ h => rings_of_separate_plates μ charts G law Z ms conv arms h.2 h.1

theorem snapshot_of_critical_coupling [TopologicalSpace.MetrizableSpace Bound]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (charts : DomainCharts) (input : CriticalPanelReadout μ) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) := by
  obtain ⟨⟨ρ,rp,rs,stable⟩,rings⟩ := ranked_reads_of_coupling charts input
  exact snapshot_of_ring_tests charts rp rs stable rings

#print axioms ranked_reads_of_coupling
#print axioms snapshot_of_critical_coupling
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
