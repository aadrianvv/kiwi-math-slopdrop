import KiwiLean.R404.RingRoughNetRead

/-! Regular radii can be selected before fixing a panel, a colour,
or the coupling for a prospective mesh sequence. -/

noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Filter MeasureTheory Metric Rim RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom PivotalAngle.Amplitude
open scoped Topology Classical

def NetReads {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) : Prop :=
  ∀ R : ℕ → ℝ, (∀ k, 0 < R k) → Tendsto R atTop atTop →
    ∃ G : ℕ → Ω → Config, (∀ k, MeasurePreserving (G k) μ (siteLaw critical)) ∧
      (∀ u i : ℝ, 0 < i → 2*i < u → eventCauchy μ (placedFace G R (fun _ => 0) u i)) ∧
      ∀ n i, cleanSquare n i → ∀ T : Fin 3 → Set ℂ, (∀ j, T j ⊆ panelNet n) →
        ∀ j, eventCauchy μ (fun k => G k ⁻¹' netSignal n i T j (R k))

theorem net_calibration {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (charts : DomainCharts) (read : NetReads μ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/10000 ∧ ∃ᶠ η in 𝓝[>] (0:ℝ),
      0 < η ∧ 2*η < ρ ∧ ∀ n i, cleanSquare n i →
        JointPanelLimits ρ (panelStep i) η (netWidth n) (panelNet n) := by
  obtain ⟨G,law,ref,_⟩ := read meshRadius mesh_pos mesh_big
  have orig (n : ℕ) : latticeFloorSite (meshRadius n) 0 = 0 := by simp [latticeFloorSite]
  obtain ⟨F,integer,B,bc,outer⟩ := face_distribution μ charts G law meshRadius mesh_pos mesh_big
    (by simpa only [orig] using ref)
  have prices (u i : ℝ) (ip : 0 < i) (gap : 2*i < u) : Tendsto
      (fun N => (siteLaw critical).real (faceDisk (u*N) ⌊i*N⌋₊)) atTop (𝓝 (F u i)) := by
    obtain ⟨v,full⟩ := all_large_limits (fun N =>
      (siteLaw critical).real (faceDisk (u*N) ⌊i*N⌋₊)) (by
        intro R rp inf
        obtain ⟨g,hl,fixed,_⟩ := read R rp inf
        obtain ⟨v,lim⟩ := eventCauchy_has_mass μ (fixed u i ip gap)
        exact ⟨v,lim.congr (face_mass_translation g hl R _ u i)⟩)
    rwa [← tendsto_nhds_unique (full.comp mesh_big) (integer u i ip gap)]
  obtain ⟨ρ,out,pos,small⟩ := (bc.dense_compl ℝ).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (show (0:ℝ) < 1/10000 by norm_num))
  obtain ⟨E,ec,inner⟩ := outer ρ out
  refine ⟨ρ,pos,small.le,?_⟩
  intro avoid
  obtain ⟨d,dp,ex⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp avoid
  have cut : 0 < min d (ρ/2) := lt_min dp (half_pos pos)
  obtain ⟨η,nE,ok⟩ := (ec.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr cut)
  obtain ⟨lt,low⟩ := lt_min_iff.mp ok.2
  have gap : 2*η < ρ := by linarith only [low]
  apply ex ⟨ok.1,lt⟩
  refine ⟨ok.1,gap,?_⟩
  intro n i clear T sub b
  apply all_large_limits
  intro R rp inf
  obtain ⟨g,hl,face,path⟩ := read R rp inf
  have raw := moving_ranked_from_face μ charts g hl R rp inf (fun _ => 0) (fun _ => 0)
    0 (fun _ => by rw [latticeDist_self]) ok.1 gap F (inner η nE ok.1 gap) face
    (fun u j jp thin => (prices u j jp thin).comp inf)
  let C := fun k => Rim.rings (ρ*R k) ⌊η*R k⌋₊ {0}
  have cond : eventCauchy μ (fun k => g k ⁻¹' C k) := by
    have eq : shiftConfig (0:Site) = id := by funext ω x; simp [shiftConfig]
    simpa only [C,origin_singleton,eq,Set.preimage_id] using raw
  have test := net_cauchy μ rp (G:=g) clear sub b (path n i clear T sub)
  obtain ⟨v,pay⟩ := eventCauchy_has_mass μ (cauchy_inter μ cond test)
  refine ⟨v,pay.congr ?_⟩
  intro k
  have mc : MeasurableSet (C k) :=
    (Pointed.origin_ring_reads ..).measurableSet (finite_euclideanDisk _)
  have mp := physical_path_measurable (panelStep i) (netWidth n) T b (rp k)
    ((panel_net_exists n).choose_spec.2.1.subset (sub 0))
  exact (hl k).measureReal_preimage (mc.inter mp).nullMeasurableSet

#print axioms net_calibration
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
