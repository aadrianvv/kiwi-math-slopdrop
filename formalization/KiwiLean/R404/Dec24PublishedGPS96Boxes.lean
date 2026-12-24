import KiwiLean.R404.Dec24GPSNoFixedJump
import KiwiLean.R404.Dec24GPSBoundaryWindows
import KiwiLean.R404.Dec24SeparatedDiskSource
/-! Close the whole-plane no-fixed-jump clause directly from the actual
bounded-box statements of GPS Prop. 9.6. Earlier native lemmas prove that
restriction to these specific dyadic open coordinate squares (half-widths 2, 4, 8, … as in (9.7)) is an embedding of
the original hit/miss state, modulo the exact GPS boundary gauge.
The published box metrics need not share constants, and the proof is
independent of which compatible whole-plane metric is chosen. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter TopologicalSpace MeasureTheory GPSBoundary GPSHereditary GPSMarks GPSPlane
open scoped ENNReal Topology

/-- Pull back the probability estimate, even when the displayed supremum
event has only its outer probability. -/
theorem PublishedOscillation96.pullback {T U Z:Type*} [MeasurableSpace T] [MeasurableSpace U]
    [PseudoMetricSpace Z] {μ:ProbabilityMeasure T} {ν:ProbabilityMeasure U}
    {f:T→U} (mp:MeasurePreserving f (μ:Measure T) (ν:Measure U))
    {ev:U→ℝ→Z} (h:PublishedOscillation96 ν ev):
    PublishedOscillation96 μ (fun x s=>ev (f x) s) := by
  intro t α hp
  obtain ⟨δ,dp,bd⟩:=h t α hp
  let E:Set U:={y | ∃s∈Ioo (t-δ) (t+δ),α<dist (ev y t) (ev y s)}
  have low: (μ:Measure T) (f ⁻¹' E)≤(ν:Measure U) E:=by
    have H:=Measure.le_map_apply (μ:=μ) mp.measurable.aemeasurable E
    rwa [mp.map_eq] at H
  exact ⟨δ,dp,(ENNReal.toReal_mono (measure_ne_top _ _) low).trans_lt bd⟩

private theorem cover_published_boxes (χ:GPSPlane.Plane≃ₜℝ×ℝ) (F:BoundaryTest GPSPlane.Plane) :
    ∃ i:ℕ,F∈boxTests χ ((2:ℝ)^(i+1)) := by
  obtain ⟨m,hm⟩:=cover_boxTests χ F
  have large:Tendsto (fun n:ℕ=>(2:ℝ)^n) atTop atTop:=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨i,hi⟩:=(large.eventually_ge_atTop (m:ℝ)).exists
  have hh:(m:ℝ)≤(2:ℝ)^(i+1):=by
    rw [pow_succ]
    linarith only [hi,pow_nonneg (by norm_num : (0:ℝ)≤2) i]
  refine ⟨i,?_⟩
  intro x hx
  obtain ⟨a,b⟩:=hm hx
  exact ⟨a.trans_le hh,b.trans_le hh⟩

abbrev SourceBoxState (χ:GPSPlane.Plane≃ₜℝ×ℝ) (i:ℕ) :=
  GPSHereditary.State (windowRelation boundOrder (boxTests χ ((2:ℝ)^(i+1))))
def sourceBoxRestriction (χ:GPSPlane.Plane≃ₜℝ×ℝ) (s:SepBound) (i:ℕ):SourceBoxState χ i :=
  windowState (boxTests χ ((2:ℝ)^(i+1))) (separatedToRaw s)

theorem no_fixed_jump_from_actual_boxes {T:Type*} [MeasurableSpace T] {μ:ProbabilityMeasure T}
    (ev:T→ℝ→SepBound) (χ:GPSPlane.Plane≃ₜℝ×ℝ) {Y:ℕ→Type*} [∀i,MetricSpace (Y i)]
    (present:∀i,SourceBoxState χ i ≃ₜ Y i)
    (osc:∀i,PublishedOscillation96 μ (fun x s=>present i (sourceBoxRestriction χ (ev x s) i))) (t:ℝ):
    ∀ᵐ x ∂(μ:Measure T),ContinuousAt (ev x) t := by
  have emb:Topology.IsEmbedding (sourceBoxRestriction χ):=
    (embedding_all_windows _ (fun n:ℕ=>boxTests_open χ ((2:ℝ)^(n+1))) (cover_published_boxes χ)).comp separatedToRaw.isEmbedding
  have all:∀ᵐ x ∂(μ:Measure T),∀i,ContinuousAt (fun s=>present i (sourceBoxRestriction χ (ev x s) i)) t:=
    ae_all_iff.mpr fun i=>no_fixed_jump_from_gps_96 (osc i) t
  filter_upwards [all] with x hx
  apply emb.isInducing.continuousAt_iff.mpr
  apply continuousAt_pi.mpr
  intro i
  exact (present i).isEmbedding.isInducing.continuousAt_iff.mpr (hx i)

#print axioms PublishedOscillation96.pullback
#print axioms no_fixed_jump_from_actual_boxes
end KiwiLean.R404.Triangular.DiskThreshold
