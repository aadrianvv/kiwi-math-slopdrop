import KiwiLean.R404.RingRoughMeshSquare

/-! The annulus follows the real mesh, while the path and square are
read exactly on integer scales. Their joint price converges along all
real scales, since every selected sequence can use the rounded read. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter Metric Rim RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam.Arms PivotalAngle.Amplitude
open scoped Topology Classical

theorem anchor_price (charts : DomainCharts) (read : IntegerPathPrices)
    {ρ η : ℝ} (ip : 0 < η) (wide : 4*η < ρ) (reg : Regular ρ η)
    {n i : ℕ} (clear : atlasClean n i) (T : Palette n) (b : Bool) :
    ∃ l : ℝ, Tendsto (fun N => panelPrice ρ (anchorWidth (panelStep i) N) η N b
      (atlasPanel T (anchor N))) atTop (𝓝 l) := by
  apply all_large_limits
  intro R rp inf
  obtain ⟨G,law,cmp,path⟩ := read.read charts R inf
  have raw := cmp.regular_cauchy (read.prices charts) law inf ip wide reg
  let C := fun k => Rim.rings (ρ*R k) ⌊η*R k⌋₊ {0}
  have cond : eventCauchy uniform (fun k => G k ⁻¹' C k) := by
    have eq : shiftConfig (0:Site) = id := by funext ω x; simp [shiftConfig]
    unfold placedRadial at raw
    simpa only [C,origin_singleton,eq,Set.preimage_id] using raw
  have pos (k) : 0 < anchor (R k) := mesh_pos _
  have test := atlas_cauchy uniform pos (G:=G) clear b (path n i clear T)
  have mc (k) : MeasurableSet (C k) :=
    (Pointed.origin_ring_reads ..).measurableSet (finite_euclideanDisk _)
  obtain ⟨v,pay⟩ := eventCauchy_has_mass uniform (cauchy_inter uniform cond test)
  obtain ⟨d,den⟩ := eventCauchy_has_mass uniform cond
  obtain ⟨c,cp,floor⟩ := ranked_rings_floor_from_rectangles charts ip (by linarith : 2*η < ρ) 1
  have low : c ≤ d := by
    apply ge_of_tendsto den
    filter_upwards [inf.eventually floor] with k ok
    rw [(law k).measureReal_preimage (mc k).nullMeasurableSet]
    exact ok {0} (by simp) (by simp)
  refine ⟨v/d,(pay.div den (cp.trans_le low).ne').congr ?_⟩
  intro k
  unfold panelPrice anchorWidth
  rw [div_mul_cancel₀ _ (rp k).ne']
  exact congrArg₂ (· / ·) ((law k).measureReal_preimage
    ((mc k).inter (atlas_measurable i T b (pos k))).nullMeasurableSet)
    ((law k).measureReal_preimage (mc k).nullMeasurableSet)

#print axioms anchor_price
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
