import KiwiLean.R404.RingRoughRouteCauchy

/-! The angular branch uses only ordinary paths on the original
critical sample. No boundary state, four-arm convergence, or price
input is needed in addition to those individual paths. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Filter MeasureTheory Metric Rim RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom PivotalAngle.Amplitude
open scoped Topology Classical

def AngularPathReads {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) : Prop :=
  ∀ R : ℕ → ℝ, (∀ k, 0 < R k) → Tendsto R atTop atTop →
    ∃ G : ℕ → Ω → Config, (∀ k, MeasurePreserving (G k) μ (siteLaw critical)) ∧
      RoadReads μ G R (fun _ => 0) ∧
      ∀ n i, cleanSquare n i → ∀ T : Fin 3 → Set ℂ, (∀ j, T j ⊆ panelNet n) →
        ∀ j, eventCauchy μ (fun k => G k ⁻¹' netSignal n i T j (R k))

theorem AngularPathReads.prices {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (read : AngularPathReads μ) (charts : DomainCharts) : RoadPrices := by
  apply road_prices (μ:=μ) charts
  intro R rp inf
  obtain ⟨G,law,paths,_⟩ := read R rp inf
  exact ⟨G,law,paths⟩

theorem regular_net_prices {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (charts : DomainCharts) (read : AngularPathReads μ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/10000 ∧ ∃ᶠ η in 𝓝[>] (0:ℝ),
      0 < η ∧ 2*η < ρ ∧ ∀ n i, cleanSquare n i →
        JointPanelLimits ρ (panelStep i) η (netWidth n) (panelNet n) := by
  have prices := read.prices charts
  obtain ⟨B,bc,outer⟩ := regular_surface prices
  obtain ⟨ρ,out,pos,small⟩ := (bc.dense_compl ℝ).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (show (0:ℝ) < 1/10000 by norm_num))
  obtain ⟨E,ec,inner⟩ := outer ρ out
  refine ⟨ρ,pos,small.le,?_⟩
  intro avoid
  obtain ⟨d,dp,ex⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp avoid
  have cut : 0 < min d (ρ/4) := lt_min dp (by positivity)
  obtain ⟨η,nE,ok⟩ := (ec.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr cut)
  obtain ⟨lt,low⟩ := lt_min_iff.mp ok.2
  have gap : 4*η < ρ := by linarith only [low]
  apply ex ⟨ok.1,lt⟩
  refine ⟨ok.1,by linarith only [gap,ok.1],?_⟩
  intro n i clear T sub b
  apply all_large_limits
  intro R rp inf
  obtain ⟨g,hl,roads,path⟩ := read R rp inf
  have raw := regular_cauchy charts prices hl inf roads ok.1 gap (inner η nE ok.1 gap)
  let C := fun k => Rim.rings (ρ*R k) ⌊η*R k⌋₊ {0}
  have cond : eventCauchy μ (fun k => g k ⁻¹' C k) := by
    have eq : shiftConfig (0:Site) = id := by funext ω x; simp [shiftConfig]
    let ex := raw
    unfold placedRadial at ex
    simpa only [C,origin_singleton,eq,Set.preimage_id] using ex
  have test := net_cauchy μ rp (G:=g) clear sub b (path n i clear T sub)
  obtain ⟨v,pay⟩ := eventCauchy_has_mass μ (cauchy_inter μ cond test)
  refine ⟨v,pay.congr ?_⟩
  intro k
  have mc : MeasurableSet (C k) :=
    (Pointed.origin_ring_reads ..).measurableSet (finite_euclideanDisk _)
  have mp := physical_path_measurable (panelStep i) (netWidth n) T b (rp k)
    ((panel_net_exists n).choose_spec.2.1.subset (sub 0))
  exact (hl k).measureReal_preimage (mc.inter mp).nullMeasurableSet

#print axioms regular_net_prices
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
