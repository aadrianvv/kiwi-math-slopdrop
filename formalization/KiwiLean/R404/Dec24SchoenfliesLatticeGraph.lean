import KiwiLean.R404.Dec24SchoenfliesLatticeDrawing

/-! Exact plane drawing interface for the actual triangular lattice;
no crossing or simplicity assertion is an extra premise. -/
noncomputable section
namespace KiwiLean.R404.Triangular.SchoenfliesGraph
open Set Function Graph
open scoped Classical

theorem canonicalLink {W : Set Site} {e : Edge} (he : valid W e) :
    (induced W).IsLink e (point e.1) (point e.2) := ⟨he,Or.inl ⟨rfl,rfl⟩⟩

theorem draw_isDrawing (W : Set Site) : IsDrawing (induced W) draw := by
  refine ⟨?_,?_,?_⟩
  · intro e he
    have hv := edge_mem_iff_valid.mp he
    have hcont : Continuous (edgePoint e.1 e.2) := by unfold edgePoint; fun_prop
    refine ⟨(chart.symm.continuous.comp hcont).continuousOn,
      (chart.symm.injective.comp (edgePoint_injective (adjacent_ne hv.2.2.1))).injOn,?_⟩
    simpa only [draw,edgePoint_zero,edgePoint_one,point] using canonicalLink hv
  · intro e x y v hl hv hm
    rcases hv with ⟨a,ha,rfl⟩
    rw [edgeArc_eq] at hm
    obtain ⟨q,hq,eq⟩ := hm
    have eq' : q = sitePoint a := chart.symm.injective eq
    rw [eq'] at hq
    have ha' := (sitePoint_mem_edgeImage_iff hl.1.2.2.1).mp hq
    simp only [mem_insert_iff,mem_singleton_iff] at ha'
    rcases hl.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases ha' with rfl|rfl <;> simp
  · intro e f he hf hne p hp hp'
    have he' := edge_mem_iff_valid.mp he
    have hf' := edge_mem_iff_valid.mp hf
    rw [edgeArc_eq] at hp hp'
    obtain ⟨q,hq,eq⟩ := hp
    obtain ⟨q',hq',eq'⟩ := hp'
    have same := chart.symm.injective (eq.trans eq'.symm)
    subst q'
    obtain ⟨z,⟨hez,hfz⟩,hqz⟩ := distinct_pairs_intersection he' hf' hne hq hq'
    subst q
    have pz : p = point z := eq.symm
    subst p
    simp only [mem_insert_iff,mem_singleton_iff] at hez hfz
    have ve : point z ∈ V(induced W) := by
      rcases hez with rfl|rfl
      · exact mem_image_of_mem point he'.1
      · exact mem_image_of_mem point he'.2.1
    have ie : (induced W).Inc e (point z) := by
      rcases hez with rfl|rfl
      · exact (canonicalLink he').inc_left
      · exact (canonicalLink he').inc_right
    have jf : (induced W).Inc f (point z) := by
      rcases hfz with rfl|rfl
      · exact (canonicalLink hf').inc_left
      · exact (canonicalLink hf').inc_right
    exact ⟨ve,ie,jf⟩

theorem draw_affine (e : Edge) (t : ℝ) :
    draw e t = (1-t) • point e.1 + t • point e.2 := by
  ext i
  fin_cases i <;> simp [draw, point, chart, GPSArc.schoenfliesCartesianChart, edgePoint, sitePoint] <;> ring

theorem edgeArc_polygonal (e : Edge) : Schoenflies.IsPolygonal (Graph.edgeArc draw e) := by
  have E : Graph.edgeArc draw e = segment ℝ (point e.1) (point e.2) := by
    rw [segment_eq_image]
    change draw e '' Icc (0:ℝ) 1 = _
    exact congrArg (fun f : ℝ → DPlane => f '' Icc (0:ℝ) 1) (funext (draw_affine e))
  rw [E]
  exact Schoenflies.isPolygonal_segment _ _

#print axioms edgeArc_polygonal
#print axioms draw_isDrawing
end KiwiLean.R404.Triangular.SchoenfliesGraph
end
