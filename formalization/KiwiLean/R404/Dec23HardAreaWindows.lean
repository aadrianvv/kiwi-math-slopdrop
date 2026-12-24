import KiwiLean.R404.Dec23MovingAreaSections
import KiwiLean.R404.Dec23UnmarkedAreaObservable

/-! True, discontinuous lattice radial/area tests become continuous at
regular levels in the topology of matched cluster supports and associated
finite area measures. In particular only null *individual spheres* at a
chosen aperture are needed, not a simultaneous density in all radii. -/
noncomputable section
namespace KiwiLean.R404.UnmarkedArea
open Set Filter MeasureTheory Metric TopologicalSpace
open scoped NNReal ENNReal Topology
variable {X Y I:Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y] [Nonempty X]

/-- `C` is the matched support, `z` the centre of the moving observation
cell. The three spatial tests exactly preserve closed/half-open endpoints.
Area endpoints will be handled separately using total mass continuity. -/
def hardSpatialWindow (C:Y→NonemptyCompacts X) (z:Y→X) (w b A:Y→ℝ) (q:Y):Set X:=
  {x|dist (z q) x≤w q ∧ b q≤viewRadius (C q) x ∧ viewRadius (C q) x<A q}

theorem tendsto_hard_spatial_area {C:Y→NonemptyCompacts X} {z:Y→X} {w b A:Y→ℝ}
    (hc:Continuous C) (hz:Continuous z) (hw:Continuous w) (hb:Continuous b) (hA:Continuous A)
    {l:Filter I} {m:I→FiniteMeasure X} {v:FiniteMeasure X} {p:I→Y} {q:Y}
    (area:Tendsto m l (𝓝 v)) (param:Tendsto p l (𝓝 q))
    (cell:(v:Measure X) {x|dist (z q) x=w q}=0)
    (lo:(v:Measure X) {x|b q=viewRadius (C q) x}=0)
    (hi:(v:Measure X) {x|viewRadius (C q) x=A q}=0):
    Tendsto (fun i=>(m i) (hardSpatialWindow C z w b A (p i))) l (𝓝 (v (hardSpatialWindow C z w b A q))):=by
  let distp:=fun y:Y×X=>dist (z y.1) y.2
  let rad:=fun y:Y×X=>viewRadius (C y.1) y.2
  have hd:Continuous distp:=(hz.comp continuous_fst).dist continuous_snd
  have hr:Continuous rad:=(hc.comp continuous_fst).dist (NonemptyCompacts.isometry_singleton.continuous.comp continuous_snd)
  let U:= {y:Y×X|distp y≤w y.1}
  let V:= {y:Y×X|b y.1≤rad y}
  let W:= {y:Y×X|rad y<A y.1}
  have he:(v:Measure X) (Prod.mk q ⁻¹' frontier (U ∩ (V ∩ W)))=0:=
    null_section_frontier_inter q (null_section_frontier_le q hd (hw.comp continuous_fst) cell)
      (null_section_frontier_inter q (null_section_frontier_le q (hb.comp continuous_fst) hr lo)
        (null_section_frontier_lt q hr (hA.comp continuous_fst) hi))
  exact moving_finite_area_section area param (U ∩ (V ∩ W))
    ((isClosed_le hd (hw.comp continuous_fst)).measurableSet.inter
    ((isClosed_le (hb.comp continuous_fst) hr).measurableSet.inter (isOpen_lt hr (hA.comp continuous_fst)).measurableSet))
    ((v.null_iff_toMeasure_null _).mpr he)

/-- The area band itself may have two independently moving endpoints.
A cluster of limiting mass different from both levels either stays in
or stays out; total area need not have an everywhere atomless law. -/
theorem hard_mass_factor {l:Filter I} {m:I→FiniteMeasure X} {v:FiniteMeasure X}
    (area:Tendsto m l (𝓝 v)) {a b:I→ℝ≥0} {α β:ℝ≥0} (ha:Tendsto a l (𝓝 α)) (hb:Tendsto b l (𝓝 β))
    (lo:α≠v.mass) (hi:v.mass≠β) {f:I→ℝ≥0} {c:ℝ≥0} (hf:Tendsto f l (𝓝 c)):
    Tendsto (fun i=>if a i≤(m i).mass ∧ (m i).mass<b i then f i else 0) l
      (𝓝 (if α≤v.mass ∧ v.mass<β then c else 0)):=by
  classical
  by_cases inside:α≤v.mass ∧ v.mass<β
  · rw [if_pos inside]
    apply hf.congr'
    filter_upwards [ha.eventually_lt area.mass (lt_of_le_of_ne inside.1 lo),area.mass.eventually_lt hb inside.2] with i A B
    rw [if_pos ⟨A.le,B⟩]
  · rw [if_neg inside]
    apply tendsto_const_nhds.congr'
    by_cases small:α≤v.mass
    · have h:β<v.mass:=lt_of_le_of_ne (le_of_not_gt (fun z=>inside ⟨small,z⟩)) hi.symm
      filter_upwards [hb.eventually_lt area.mass h] with i e
      rw [if_neg (fun H=>e.not_gt H.2)]
    · filter_upwards [area.mass.eventually_lt ha (lt_of_not_ge small)] with i e
      rw [if_neg (fun H=>e.not_ge H.1)]

#print axioms tendsto_hard_spatial_area
#print axioms hard_mass_factor
end KiwiLean.R404.UnmarkedArea
end
