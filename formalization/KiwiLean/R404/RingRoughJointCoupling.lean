import KiwiLean.R404.RingRoughCoupled

/-! Regularity is selected once, before the meshes and their couplings.
The finite-net positive path events can then be intersected with the
actual ranked annuli at no further continuity cost. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Filter MeasureTheory Metric Rim RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom PivotalAngle.Amplitude
open scoped Topology Classical

theorem coupled_joint_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (charts : DomainCharts) (read : CoupledPanelReads μ)
    (F : ℝ → ℝ → ℝ) (limit : ∀ u i, 0 < i → 2*i < u → Tendsto
      (fun N => (siteLaw critical).real (faceDisk (u*N) ⌊i*N⌋₊)) atTop (𝓝 (F u i)))
    {ρ η : ℝ} (ip : 0 < η) (thin : 2*η < ρ)
    (reg : ContinuousAt (fun z : ℝ × ℝ => F z.1 z.2) (ρ,η)) (n i : ℕ) :
    JointPanelLimits ρ (panelStep i) η (panelStep n) (panelNet n) := by
  intro T sub b
  apply all_large_limits
  intro R rp inf
  obtain ⟨G,law,face,path⟩ := read R rp inf
  have raw := moving_ranked_from_face μ charts G law R rp inf (fun _ => 0) (fun _ => 0)
    0 (fun _ => by rw [latticeDist_self]) ip thin F reg face
    (fun u j jp gap => (limit u j jp gap).comp inf)
  let C := fun k => Rim.rings (ρ*R k) ⌊η*R k⌋₊ {0}
  let P := fun k => physicalPath (panelStep i) (panelStep n) T b (R k)
  have cond : eventCauchy μ (fun k => G k ⁻¹' C k) := by
    have eq : shiftConfig (0:Site) = id := by funext ω x; simp [shiftConfig]
    simpa only [C,origin_singleton,eq,Set.preimage_id] using raw
  obtain ⟨v,pay⟩ := eventCauchy_has_mass μ (cauchy_inter μ cond (path n i T sub b))
  refine ⟨v,pay.congr ?_⟩
  intro k
  have mc : MeasurableSet (C k) :=
    (Pointed.origin_ring_reads ..).measurableSet (finite_euclideanDisk _)
  have mp : MeasurableSet (P k) := physical_path_measurable _ _ _ _ (rp k)
    ((panel_net_exists n).choose_spec.2.1.subset (sub 0))
  exact (law k).measureReal_preimage (mc.inter mp).nullMeasurableSet

theorem coupled_calibration {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (charts : DomainCharts) (read : CoupledPanelReads μ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/10000 ∧ ∃ᶠ η in 𝓝[>] (0:ℝ),
      0 < η ∧ 2*η < ρ ∧ ∀ n i, JointPanelLimits ρ (panelStep i) η (panelStep n) (panelNet n) := by
  obtain ⟨F,limit,B,bc,outer⟩ := common_face_surface charts read
  obtain ⟨ρ,out,pos,small⟩ := (bc.dense_compl ℝ).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (show (0:ℝ) < 1/10000 by norm_num))
  obtain ⟨E,ec,inner⟩ := outer ρ out
  refine ⟨ρ,pos,small.le,?_⟩
  intro avoid
  obtain ⟨b,bp,ex⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp avoid
  have cut : 0 < min b (ρ/2) := lt_min bp (half_pos pos)
  obtain ⟨η,nE,ok⟩ := (ec.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr cut)
  obtain ⟨lt,low⟩ := lt_min_iff.mp ok.2
  have gap : 2*η < ρ := by linarith only [low]
  exact ex ⟨ok.1,lt⟩ ⟨ok.1,gap,coupled_joint_limit charts read F limit ok.1 gap
    (inner η nE ok.1 gap)⟩

#print axioms coupled_joint_limit
#print axioms coupled_calibration
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
