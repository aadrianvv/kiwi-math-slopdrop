import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba

/-! Portmanteau for a moving aperture of a moving *finite* area measure.
The tested domain is a Borel section; its parameters include the moving
cluster and the cell, area and radius levels. No uniformity of a pointwise
central limit, density of the limit area, or atomlessness at every level. -/
noncomputable section
namespace KiwiLean.R404.UnmarkedArea
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
variable {X Y I:Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y] [Nonempty X]

private theorem dirac_prod_section (y:Y) (m:ProbabilityMeasure X) (S:Set (Y×X)) (hs:MeasurableSet S):
    ((diracProba y).prod m) S=m (Prod.mk y ⁻¹' S):=by
  change (((Measure.dirac y).prod (m:Measure X)) S).toNNReal=_
  rw [Measure.dirac_prod,Measure.map_apply measurable_prodMk_left hs]
  rfl

/-- Weak convergence of finite measures and a converging support/level
parameter suffice even for the genuine hard event; the required null
frontier is evaluated under the limiting area *only* at the limit support. -/
theorem moving_finite_area_section {l:Filter I} {m:I→FiniteMeasure X} {v:FiniteMeasure X}
    {p:I→Y} {q:Y} (area:Tendsto m l (𝓝 v)) (param:Tendsto p l (𝓝 q))
    (S:Set (Y×X)) (hs:MeasurableSet S) (edge:v (Prod.mk q ⁻¹' frontier S)=0):
    Tendsto (fun i=>(m i) (Prod.mk (p i) ⁻¹' S)) l (𝓝 (v (Prod.mk q ⁻¹' S))):=by
  classical
  by_cases z:v=0
  · subst v
    simp only [FiniteMeasure.coeFn_zero, Pi.zero_apply]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun i=>(m i).mass) l (𝓝 0) by simpa only [FiniteMeasure.zero_mass] using area.mass)
      (fun _=>zero_le _) (fun i=>(m i).apply_le_mass _)
  have norm:=FiniteMeasure.tendsto_normalize_of_tendsto area z
  have joint:Tendsto (fun i=>(diracProba (p i)).prod (m i).normalize) l (𝓝 ((diracProba q).prod v.normalize)):=
    ProbabilityMeasure.continuous_prod.continuousAt.comp ((continuous_diracProba.continuousAt.comp param).prodMk_nhds norm)
  have null:((diracProba q).prod v.normalize) (frontier S)=0:=by
    rw [dirac_prod_section _ _ _ isClosed_frontier.measurableSet,v.normalize_eq_of_nonzero z,edge,mul_zero]
  have raw:=ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto joint null
  simp only [dirac_prod_section _ _ _ hs] at raw
  simpa only [←FiniteMeasure.self_eq_mass_mul_normalize] using area.mass.mul raw

/-- Any finite union of hazards consisting of equalities of continuous
real observables may be discarded, provided the limiting area of each
level is zero. Useful for cell radius and inner/outer cluster radius. -/
theorem null_section_frontier_le {v:FiniteMeasure X} (q:Y) {f g:Y×X→ℝ}
    (hf:Continuous f) (hg:Continuous g) (zero:(v:Measure X) {x|f (q,x)=g (q,x)}=0):
    (v:Measure X) (Prod.mk q ⁻¹' frontier {s|f s≤g s})=0:=
  measure_mono_null (fun _ hx=>frontier_le_subset_eq hf hg hx) zero

theorem null_section_frontier_lt {v:FiniteMeasure X} (q:Y) {f g:Y×X→ℝ}
    (hf:Continuous f) (hg:Continuous g) (zero:(v:Measure X) {x|f (q,x)=g (q,x)}=0):
    (v:Measure X) (Prod.mk q ⁻¹' frontier {s|f s<g s})=0:=
  measure_mono_null (fun _ hx=>frontier_lt_subset_eq hf hg hx) zero

theorem null_section_frontier_inter {v:FiniteMeasure X} (q:Y) {S T:Set (Y×X)}
    (h:(v:Measure X) (Prod.mk q ⁻¹' frontier S)=0) (k:(v:Measure X) (Prod.mk q ⁻¹' frontier T)=0):
    (v:Measure X) (Prod.mk q ⁻¹' frontier (S∩T))=0:=
  measure_mono_null (fun _ hx=>frontier_inter_subset S T hx) (measure_union_null h k)

#print axioms moving_finite_area_section
#print axioms null_section_frontier_inter
end KiwiLean.R404.UnmarkedArea
end
