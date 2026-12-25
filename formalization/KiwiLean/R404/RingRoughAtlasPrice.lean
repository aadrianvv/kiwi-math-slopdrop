import KiwiLean.R404.RingRoughAtlasRead

/-! Conditional panel prices follow from single, straight-sided
critical paths. Both numerator and denominator are taken on each
actual mesh, with the denominator bounded below by rectangle roads. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Filter MeasureTheory Metric Rim RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom PivotalAngle.Amplitude
open scoped Topology Classical

def FlatAngularReads {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) : Prop :=
  ∀ R : ℕ → ℝ, (∀ k, 0 < R k) → Tendsto R atTop atTop →
    ∃ G : ℕ → Ω → Config, (∀ k, MeasurePreserving (G k) μ (siteLaw critical)) ∧
      PortalReads μ G R (fun _ => 0) ∧
      ∀ n i, atlasClean n i → ∀ T : Palette n, ∀ j,
        eventCauchy μ (fun k => G k ⁻¹' atlasSignal i T j (R k))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem compare_portals (charts : DomainCharts)
    {G : ℕ → Ω → Config} (law : ∀ n, MeasurePreserving (G n) μ (siteLaw critical))
    {R : ℕ → ℝ} (inf : Tendsto R atTop atTop) {z : ℕ → Site} (read : PortalReads μ G R z) :
    RadialComparison μ G R z :=
  fun _ _ _ _ _ => portal_bracket charts law inf read

theorem FlatAngularReads.prices (read : FlatAngularReads μ) (charts : DomainCharts) :
    RoadPrices := by
  apply comparison_prices (μ:=μ)
  intro R rp inf
  obtain ⟨G,law,paths,_⟩ := read R rp inf
  exact ⟨G,law,compare_portals charts law inf paths⟩

theorem atlas_price (charts : DomainCharts) (read : FlatAngularReads μ)
    {ρ η : ℝ} (ip : 0 < η) (wide : 4*η < ρ) (reg : Regular ρ η)
    {n i : ℕ} (clear : atlasClean n i) (T : Palette n) (b : Bool) :
    ∃ l : ℝ, Tendsto (fun N => panelPrice ρ (panelStep i) η N b (atlasPanel T N)) atTop (𝓝 l) := by
  apply all_large_limits
  intro R rp inf
  obtain ⟨G,law,ports,path⟩ := read R rp inf
  have cmp := compare_portals charts law inf ports
  have raw := cmp.regular_cauchy (read.prices charts) law inf ip wide reg
  let C := fun k => Rim.rings (ρ*R k) ⌊η*R k⌋₊ {0}
  have cond : eventCauchy μ (fun k => G k ⁻¹' C k) := by
    have eq : shiftConfig (0:Site) = id := by funext ω x; simp [shiftConfig]
    unfold placedRadial at raw
    simpa only [C,origin_singleton,eq,Set.preimage_id] using raw
  have test := atlas_cauchy μ rp (G:=G) clear b (path n i clear T)
  have mc (k) : MeasurableSet (C k) :=
    (Pointed.origin_ring_reads ..).measurableSet (finite_euclideanDisk _)
  obtain ⟨v,pay⟩ := eventCauchy_has_mass μ (cauchy_inter μ cond test)
  obtain ⟨d,den⟩ := eventCauchy_has_mass μ cond
  obtain ⟨c,cp,floor⟩ := ranked_rings_floor_from_rectangles charts ip (by linarith : 2*η < ρ) 1
  have low : c ≤ d := by
    apply ge_of_tendsto den
    filter_upwards [inf.eventually floor] with k ok
    rw [(law k).measureReal_preimage (mc k).nullMeasurableSet]
    exact ok {0} (by simp) (by simp)
  refine ⟨v/d,(pay.div den (cp.trans_le low).ne').congr ?_⟩
  intro k
  exact congrArg₂ (· / ·) ((law k).measureReal_preimage
    ((mc k).inter (atlas_measurable i T b (rp k))).nullMeasurableSet)
    ((law k).measureReal_preimage (mc k).nullMeasurableSet)

#print axioms atlas_price
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
