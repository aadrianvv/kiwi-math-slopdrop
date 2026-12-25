import KiwiLean.R404.RingRoughSequence

/-! The two types of events to be read separately under a coupling.
Only the ordinary centred face arms and positive path events are
specified. Their joint prices and the graph-pairing predicate of the
ranked experiment are not hypotheses. -/

noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Filter MeasureTheory Metric Rim RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom PivotalAngle.Amplitude
open scoped Topology Classical

def physicalPath (δ r : ℝ) (T : Fin 3 → Set ℂ) (b : Bool) (N : ℝ) : Set Config :=
  let S := physicalPanel r N T
  {ω | across (openSites (square ⌊δ*N⌋₊ b ω) ∩ S 0) (S 1) (S 2)}

theorem physical_path_measurable (δ r : ℝ) (T : Fin 3 → Set ℂ) (b : Bool)
    {N : ℝ} (np : 0 < N) (fin : (T 0).Finite) : MeasurableSet (physicalPath δ r T b N) := by
  let S := physicalPanel r N T
  have bounded : (S 0).Finite := by
    refine (fin.biUnion fun z _ => finite_euclideanDisk ((r+‖z‖)*N)).subset ?_
    rintro x ⟨z,hz,near⟩
    refine mem_iUnion₂.mpr ⟨z,hz,?_⟩
    have low := (dist_triangle (center x/(N:ℂ)) z 0).trans_lt (add_lt_add_left near _)
    rw [dist_zero_right,dist_zero_right,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos np,
      center_norm,div_lt_iff₀ np] at low
    exact low
  apply ReadsColors.measurableSet _ bounded
  intro ω ν eq
  have same : openSites (square ⌊δ*N⌋₊ b ω) ∩ S 0 = openSites (square ⌊δ*N⌋₊ b ν) ∩ S 0 := by
    ext x
    by_cases inS : x ∈ S 0
    · simp [openSites,square,eq inS]
    simp [inS]
  exact iff_of_eq (congrArg (fun U => across U (S 1) (S 2)) same)

def CoupledPanelReads {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) : Prop :=
  ∀ R : ℕ → ℝ, (∀ n, 0 < R n) → Tendsto R atTop atTop →
    ∃ G : ℕ → Ω → Config, (∀ n, MeasurePreserving (G n) μ (siteLaw critical)) ∧
      (∀ u i : ℝ, 0 < i → 2*i < u → eventCauchy μ (placedFace G R (fun _ => 0) u i)) ∧
      ∀ n i : ℕ, ∀ T : Fin 3 → Set ℂ, (∀ j, T j ⊆ panelNet n) →
        ∀ b : Bool, eventCauchy μ (fun k => G k ⁻¹' physicalPath (panelStep i) (panelStep n) T b (R k))

theorem common_face_surface {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (charts : DomainCharts) (read : CoupledPanelReads μ) :
    ∃ F : ℝ → ℝ → ℝ,
      (∀ u i, 0 < i → 2*i < u → Tendsto
        (fun N => (siteLaw critical).real (faceDisk (u*N) ⌊i*N⌋₊)) atTop (𝓝 (F u i))) ∧
      ∃ B : Set ℝ, B.Countable ∧ ∀ ρ ∉ B, ∃ E : Set ℝ, E.Countable ∧
        ∀ η ∉ E, 0 < η → 2*η < ρ → ContinuousAt (fun z : ℝ × ℝ => F z.1 z.2) (ρ,η) := by
  obtain ⟨G,law,ref,_⟩ := read meshRadius mesh_pos mesh_big
  have orig (n : ℕ) : latticeFloorSite (meshRadius n) 0 = 0 := by simp [latticeFloorSite]
  obtain ⟨F,integer,regular⟩ := face_distribution μ charts G law meshRadius mesh_pos mesh_big
    (by simpa only [orig] using ref)
  refine ⟨F,?_,regular⟩
  intro u i ip gap
  obtain ⟨v,full⟩ := all_large_limits (fun N =>
    (siteLaw critical).real (faceDisk (u*N) ⌊i*N⌋₊)) (by
      intro R rp inf
      obtain ⟨g,hl,fixed,_⟩ := read R rp inf
      obtain ⟨v,lim⟩ := eventCauchy_has_mass μ (fixed u i ip gap)
      exact ⟨v,lim.congr (face_mass_translation g hl R _ u i)⟩)
  have eq : v = F u i := tendsto_nhds_unique (full.comp mesh_big) (integer u i ip gap)
  rwa [← eq]

#print axioms physical_path_measurable
#print axioms common_face_surface
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
