import KiwiLean.R404.TriangularSimpleCrossings
import KiwiLean.R404.TriangularOuterFaceBridge

/-! R404: existence of a literal lower representative in every open
crossing cluster. The sole planar input is the classical accessibility
of each point of a crosscut from its upper component. The finite
extremal argument and same-cluster conclusion are proved. -/

noncomputable section

open Set
open scoped Classical

namespace KiwiLean.R404.Triangular.RectangleCrossing

variable {s : ℕ} (r : RectangleCrossing s)

theorem convex_exteriorBand (s : ℕ) : Convex ℝ (exteriorBand s) := by
  have he : exteriorBand s = Icc (s : ℝ) (2*(s : ℝ)) ×ˢ (univ : Set ℝ) := by
    ext x; simp [exteriorBand]
  rw [he]
  exact (convex_Icc _ _).prod convex_univ

theorem trace_subset_exteriorBand : r.trace ⊆ exteriorBand s := by
  intro z hz
  obtain ⟨i,⟨q,hq,rfl⟩⟩ := mem_iUnion.mp hz
  have ha (j : Fin (r.length+2)) : sitePoint (r.path j) ∈ exteriorBand s := by
    obtain ⟨hL,hR⟩ := (r.inside j).1
    change (s : ℝ) ≤ ((r.path j).1 : ℝ) ∧ ((r.path j).1 : ℝ) ≤ 2*(s : ℝ)
    exact_mod_cast And.intro hL hR
  have hp := convex_exteriorBand s (ha i.castSucc) (ha i.succ)
    (sub_nonneg.mpr hq.2) hq.1 (sub_add_cancel _ _)
  have he : edgePoint (r.path i.castSucc) (r.path i.succ) q =
      (1-q) • sitePoint (r.path i.castSucc) + q • sitePoint (r.path i.succ) := by
    apply Prod.ext <;> simp only [edgePoint,sitePoint,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  exact he.symm ▸ hp

theorem isClosed_trace : IsClosed r.trace :=
  isClosed_iUnion_of_finite fun i => isClosed_edgeImage (r.path i.castSucc) (r.path i.succ)

theorem upperPlane_subset : r.upperPlane ⊆ exteriorBand s ∩ r.traceᶜ := by
  rintro x ⟨_,_,hj⟩
  exact hj.source_mem

theorem mem_upperPlane_of_joinedIn {x y : Plane}
    (hxy : JoinedIn (exteriorBand s ∩ r.traceᶜ) x y) (hy : y ∈ r.upperPlane) :
    x ∈ r.upperPlane := by
  obtain ⟨z,hz,hj⟩ := hy
  exact ⟨z,hz,hxy.trans hj⟩

/-- Only the easy frontier inclusion is proved here: a point of the
band away from the closed trace can be connected to nearby upper
points inside a convex small ball that misses the trace. -/
theorem mem_upperPlane_of_mem_closure_off_trace {x : Plane}
    (hB : x ∈ exteriorBand s) (hC : x ∈ closure r.upperPlane) (hT : x ∉ r.trace) :
    x ∈ r.upperPlane := by
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp r.isClosed_trace.isOpen_compl x hT
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hC ε hε
  have hConv : Convex ℝ (Metric.ball x ε ∩ exteriorBand s) :=
    (convex_ball x ε).inter (convex_exteriorBand s)
  have hx' : x ∈ Metric.ball x ε ∩ exteriorBand s := ⟨Metric.mem_ball_self hε,hB⟩
  have hy' : y ∈ Metric.ball x ε ∩ exteriorBand s :=
    ⟨Metric.mem_ball.mpr ((dist_comm y x).trans_lt hd),(r.upperPlane_subset hy).1⟩
  have hj := (hConv.isPathConnected ⟨x,hx'⟩).joinedIn _ hx' _ hy'
  exact r.mem_upperPlane_of_joinedIn (hj.mono (fun _ hz => ⟨hz.2,hball hz.1⟩)) hy

/-- The nontrivial half of the usual topological crosscut frontier
lemma, stated only in the actual coordinate band. The hypothesis is
not an axiom and says nothing about probabilities or representatives. -/
def CrosscutTraceAccessible (s : ℕ) : Prop :=
  ∀ r : RectangleCrossing s, r.trace ⊆ closure r.upperPlane

theorem trace_eq_relative_upperFrontier (h : CrosscutTraceAccessible s) :
    r.trace = (exteriorBand s ∩ closure r.upperPlane) \ r.upperPlane := by
  ext x
  constructor
  · intro hx
    exact ⟨⟨r.trace_subset_exteriorBand hx,h r hx⟩,fun hn => (r.upperPlane_subset hn).2 hx⟩
  · rintro ⟨⟨hB,hC⟩,hn⟩
    exact not_not.mp fun ht => hn (r.mem_upperPlane_of_mem_closure_off_trace hB hC ht)

theorem upperPlane_mono_of_lowerTrace {v : RectangleCrossing s}
    (hv : v.trace ⊆ r.upperPlaneᶜ) : r.upperPlane ⊆ v.upperPlane := by
  intro x hx
  obtain ⟨z,hz,hj⟩ := hx
  refine ⟨z,hz,⟨hj.somePath,?_⟩⟩
  intro a
  have hja : JoinedIn (exteriorBand s ∩ r.traceᶜ) x (hj.somePath a) := by
    have hh : JoinedIn (exteriorBand s ∩ r.traceᶜ) (hj.somePath 0) (hj.somePath a) :=
      ⟨hj.somePath.subpath 0 a,fun _ => hj.somePath_mem _⟩
    simpa only [Path.source] using hh
  have hup := r.mem_upperPlane_of_joinedIn hja.symm ⟨z,hz,hj⟩
  exact ⟨(hj.somePath_mem a).1,fun ht => hv ht hup⟩

theorem upperPlane_ssubset_of_lowerCompetitor (h : CrosscutTraceAccessible s)
    {v : RectangleCrossing s} (hv : r.lowerCompetitor v) :
    r.upperPlane ⊂ v.upperPlane := by
  apply lt_of_le_not_ge (r.upperPlane_mono_of_lowerTrace hv.2.1)
  intro h'
  have he := Subset.antisymm (r.upperPlane_mono_of_lowerTrace hv.2.1) h'
  exact hv.1 (by rw [r.trace_eq_relative_upperFrontier h,v.trace_eq_relative_upperFrontier h,he])

theorem vertices_connected (r : RectangleCrossing s) {x y : Site}
    (hx : x ∈ r.vertices) (hy : y ∈ r.vertices) : Walk r.vertices x y :=
  walk_between_finitePath_vertices r.path r.edge hx hy

/-- Maximizing the upper component among the finitely many crossings
in the fixed open cluster produces a representative in that same
cluster. There is no maximization over all open clusters. -/
theorem exists_representative_in_same_crossing_cluster (h : CrosscutTraceAccessible s)
    {ω : Config} (ho : r.allOpen ω) : ∃ v : RectangleCrossing s, ω ∈ v.representativeEvent ∧
      ∀ x ∈ v.vertices, Walk (openSites ω ∩ attachmentRectangle s) (r.path 0) x := by
  let U := openSites ω ∩ attachmentRectangle s
  let T : Set (RectangleCrossing s) := {v | ∀ x ∈ v.vertices, Walk U (r.path 0) x}
  have hU (v : RectangleCrossing s) (hov : v.allOpen ω) : v.vertices ⊆ U := by
    intro x hx
    exact ⟨hov hx,by obtain ⟨i,rfl⟩ := hx; exact v.inside i⟩
  have hr : r ∈ T := fun x hx => (r.vertices_connected ⟨0,rfl⟩ hx).mono (hU r ho)
  obtain ⟨v,hv,hmax⟩ := Set.Finite.exists_maximalFor
    (fun q : RectangleCrossing s => q.upperPlane) T (Set.toFinite T) ⟨r,hr⟩
  refine ⟨v,⟨fun x hx => (Walk.target_mem (hv x hx)).1,?_⟩,hv⟩
  rintro ⟨w,hw,hwo⟩
  obtain ⟨a,haw,hav⟩ := hw.2.2
  have hwT : w ∈ T := fun x hx => (hv a hav).trans
    ((w.vertices_connected haw hx).mono (hU w hwo))
  have hs := v.upperPlane_ssubset_of_lowerCompetitor h hw
  exact (not_le_of_gt hs) (hmax hwT hs.le)

#print axioms upperPlane_ssubset_of_lowerCompetitor
#print axioms exists_representative_in_same_crossing_cluster

end KiwiLean.R404.Triangular.RectangleCrossing
