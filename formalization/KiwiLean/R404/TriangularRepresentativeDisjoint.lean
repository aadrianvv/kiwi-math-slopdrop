import KiwiLean.R404.TriangularCrosscutStrictLowerSplice

/-! R404: distinct lower representative traces are vertex-disjoint.
The remaining input is only the ordinary topological two-side
crosscut theorem in a coordinate band. The actual lower excursion
and its splice are established by the previous modules. -/

noncomputable section

open Set
open scoped Classical

namespace KiwiLean.R404.Triangular.RectangleCrossing

variable {s : ℕ} (r : RectangleCrossing s)

def lowerPlane : Set Plane :=
  {y | ∃ z : Plane, z.2 < -(3*(s : ℝ)) ∧ JoinedIn (exteriorBand s ∩ r.traceᶜ) y z}

theorem lowerPlane_subset : r.lowerPlane ⊆ exteriorBand s ∩ r.traceᶜ := by
  rintro x ⟨_,_,hj⟩
  exact hj.source_mem

theorem mem_lowerPlane_of_joinedIn {x y : Plane}
    (hxy : JoinedIn (exteriorBand s ∩ r.traceᶜ) x y) (hy : y ∈ r.lowerPlane) :
    x ∈ r.lowerPlane := by
  obtain ⟨z,hz,hj⟩ := hy
  exact ⟨z,hz,hxy.trans hj⟩

theorem mem_lowerPlane_of_mem_closure_off_trace {x : Plane}
    (hB : x ∈ exteriorBand s) (hC : x ∈ closure r.lowerPlane) (hT : x ∉ r.trace) :
    x ∈ r.lowerPlane := by
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp r.isClosed_trace.isOpen_compl x hT
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hC ε hε
  have hConv : Convex ℝ (Metric.ball x ε ∩ exteriorBand s) :=
    (convex_ball x ε).inter (convex_exteriorBand s)
  have hx' : x ∈ Metric.ball x ε ∩ exteriorBand s := ⟨Metric.mem_ball_self hε,hB⟩
  have hy' : y ∈ Metric.ball x ε ∩ exteriorBand s :=
    ⟨Metric.mem_ball.mpr ((dist_comm y x).trans_lt hd),(r.lowerPlane_subset hy).1⟩
  have hj := (hConv.isPathConnected ⟨x,hx'⟩).joinedIn _ hx' _ hy'
  exact r.mem_lowerPlane_of_joinedIn (hj.mono (fun _ hz => ⟨hz.2,hball hz.1⟩)) hy

theorem trace_eq_relative_lowerFrontier (h : r.trace ⊆ closure r.lowerPlane) :
    r.trace = (exteriorBand s ∩ closure r.lowerPlane) \ r.lowerPlane := by
  ext x
  constructor
  · intro hx
    exact ⟨⟨r.trace_subset_exteriorBand hx,h hx⟩,fun hn => (r.lowerPlane_subset hn).2 hx⟩
  · rintro ⟨⟨hB,hC⟩,hn⟩
    exact not_not.mp fun ht => hn (r.mem_lowerPlane_of_mem_closure_off_trace hB hC ht)

/-- Narrow standard crosscut-topology input: every point of the
crosscut is approached from each side, and the upper and lower
components are disjoint. No splicing, counting or probability
condition is part of this input. -/
def CrosscutTwoSides (s : ℕ) : Prop :=
  ∀ r : RectangleCrossing s, r.trace ⊆ closure r.upperPlane ∧
    r.trace ⊆ closure r.lowerPlane ∧ Disjoint r.upperPlane r.lowerPlane

theorem CrosscutTwoSides.accessible {s : ℕ} (h : CrosscutTwoSides s) : CrosscutTraceAccessible s :=
  fun r => (h r).1

theorem lowerPlane_mono_of_avoids_trace {v : RectangleCrossing s}
    (h : Disjoint r.lowerPlane v.trace) : r.lowerPlane ⊆ v.lowerPlane := by
  intro x hx
  obtain ⟨z,hz,hj⟩ := hx
  refine ⟨z,hz,⟨hj.somePath,?_⟩⟩
  intro a
  have hja : JoinedIn (exteriorBand s ∩ r.traceᶜ) x (hj.somePath a) := by
    have hh : JoinedIn (exteriorBand s ∩ r.traceᶜ) (hj.somePath 0) (hj.somePath a) :=
      ⟨hj.somePath.subpath 0 a,fun _ => hj.somePath_mem _⟩
    simpa only [Path.source] using hh
  have hdown := r.mem_lowerPlane_of_joinedIn hja.symm ⟨z,hz,hj⟩
  exact ⟨(hj.somePath_mem a).1,fun ht => Set.disjoint_left.mp h hdown ht⟩

/-- Two distinct lower representatives cannot touch. Otherwise each
would have no strictly lower excursion relative to the other (else
the verified splice gives a competitor). Their lower regions would
therefore coincide by mutual inclusion, forcing equal traces. -/
theorem disjoint_vertices_of_distinct_trace_representatives (hs : 0 < s) (h : CrosscutTwoSides s)
    {ω : Config} {v : RectangleCrossing s} (hr : ω ∈ r.representativeEvent)
    (hv : ω ∈ v.representativeEvent) (hNe : r.trace ≠ v.trace) :
    Disjoint r.vertices v.vertices := by
  by_contra hn
  obtain ⟨x,hxr,hxv⟩ := Set.not_disjoint_iff_nonempty_inter.mp hn
  have hrv : Disjoint r.lowerPlane v.trace := by
    apply Set.disjoint_left.mpr
    intro z hz hzt
    have hzT := (r.lowerPlane_subset hz).2
    have hzU : z ∉ r.upperPlane := fun hup => Set.disjoint_left.mp (h r).2.2 hup hz
    obtain ⟨w,hw,hwo⟩ := r.exists_lowerCompetitor_of_touch_and_strictLower_point hs hr.1 hv.1
      ⟨x,hxv,hxr⟩ hzt hzT hzU
    exact hr.2 ⟨w,hw,hwo⟩
  have hvr : Disjoint v.lowerPlane r.trace := by
    apply Set.disjoint_left.mpr
    intro z hz hzt
    have hzT := (v.lowerPlane_subset hz).2
    have hzU : z ∉ v.upperPlane := fun hup => Set.disjoint_left.mp (h v).2.2 hup hz
    obtain ⟨w,hw,hwo⟩ := v.exists_lowerCompetitor_of_touch_and_strictLower_point hs hv.1 hr.1
      ⟨x,hxr,hxv⟩ hzt hzT hzU
    exact hv.2 ⟨w,hw,hwo⟩
  have he := Subset.antisymm (r.lowerPlane_mono_of_avoids_trace hrv) (v.lowerPlane_mono_of_avoids_trace hvr)
  exact hNe (by rw [r.trace_eq_relative_lowerFrontier (h r).2.1,
    v.trace_eq_relative_lowerFrontier (h v).2.1,he])

theorem vertices_eq_of_trace_eq {v : RectangleCrossing s} (h : r.trace = v.trace) :
    r.vertices = v.vertices := by
  ext x
  rw [← r.sitePoint_mem_trace_iff_vertices,← v.sitePoint_mem_trace_iff_vertices,h]

theorem representativeEvent_eq_of_trace_eq {v : RectangleCrossing s} (h : r.trace = v.trace) :
    r.representativeEvent = v.representativeEvent := by
  have hv := r.vertices_eq_of_trace_eq h
  have hu : r.upperPlane = v.upperPlane := by
    unfold RectangleCrossing.upperPlane
    rw [h]
  ext ω
  simp only [representativeEvent,mem_ofPred_eq,allOpen,lowerCompetitor,hv,hu,h]

abbrev CrossingTrace (s : ℕ) := Set.range (trace (s := s))

instance : Finite (CrossingTrace s) := (Set.finite_range _).to_subtype
instance : Fintype (CrossingTrace s) := Fintype.ofFinite _

def canonicalCrossing (T : CrossingTrace s) : RectangleCrossing s := T.property.choose

@[simp] theorem trace_canonicalCrossing (T : CrossingTrace s) :
    (canonicalCrossing T).trace = T.val :=
  T.property.choose_spec

theorem canonicalCrossing_disjoint_of_representatives (hs : 0 < s) (h : CrosscutTwoSides s)
    {ω : Config} {T T' : CrossingTrace s} (hn : T ≠ T')
    (hT : ω ∈ (canonicalCrossing T).representativeEvent)
    (hT' : ω ∈ (canonicalCrossing T').representativeEvent) :
    Disjoint (canonicalCrossing T).vertices (canonicalCrossing T').vertices := by
  apply disjoint_vertices_of_distinct_trace_representatives _ hs h hT hT'
  exact fun he => hn (Subtype.ext (by simpa only [trace_canonicalCrossing] using he))

#print axioms disjoint_vertices_of_distinct_trace_representatives
#print axioms canonicalCrossing_disjoint_of_representatives

end KiwiLean.R404.Triangular.RectangleCrossing
