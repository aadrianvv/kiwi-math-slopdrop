import KiwiLean.R404.Dec24SchoenfliesLatticeFace
import KiwiLean.R404.TriangularLowerRepresentative

/-! Read any original simple finite lattice path into the donor graph
without adding chords or changing its actual straight-edge trace. -/
noncomputable section
namespace KiwiLean.R404.Triangular.SchoenfliesGraph
open Set Function Graph
open scoped Classical

theorem original_trace_succ {n : ℕ} (f : Fin (n+2) → Site) :
    finitePathTrace f = edgeImage (f 0) (f 1) ∪ finitePathTrace (fun i : Fin (n+1) => f i.succ) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    revert hi
    refine Fin.cases ?_ (fun j => ?_) i
    · intro hi; exact Or.inl (by simpa using hi)
    · intro hi; exact Or.inr (mem_iUnion.mpr ⟨j,by simpa using hi⟩)
  · rintro (hx|hx)
    · exact mem_iUnion.mpr ⟨0,by simpa using hx⟩
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨j.succ,by simpa using hj⟩

theorem original_path_forward {W : Set Site} : ∀ {n : ℕ} (f : Fin (n+1) → Site),
    Injective f → (∀ i, f i ∈ W) → (∀ i : Fin n, adjacent (f i.castSucc) (f i.succ)) →
    ∃ D : List Edge, D.length = n ∧ (induced W).IsPath (point (f 0)) D (point (f (Fin.last n))) ∧
      (induced W).walkVertices (point (f 0)) D ⊆ point '' Set.range f ∧
      Graph.edgesCover draw D = chart.symm '' finitePathTrace f := by
  intro n
  induction n with
  | zero =>
    intro f fi fw fe
    refine ⟨[],rfl,?_,?_,?_⟩
    · have eq : Fin.last 0 = (0:Fin 1) := Fin.ext rfl
      rw [eq]; exact .nil (mem_image_of_mem point (fw 0))
    · simp only [Graph.walkVertices_nil,singleton_subset_iff]
      exact mem_image_of_mem point (mem_range_self 0)
    · simp [finitePathTrace]
  | succ n ih =>
    intro f fi fw fe
    let g (i : Fin (n+1)) := f i.succ
    have ge (i : Fin n) : adjacent (g i.castSucc) (g i.succ) := by simpa [g] using fe i.succ
    obtain ⟨D,len,dp,dv,dc⟩ := ih g (fi.comp (Fin.succ_injective _)) (fun i => fw i.succ) ge
    obtain ⟨e,hl⟩ := exists_link (fw 0) (fw 1) (by simpa using fe 0)
    have first : g 0 = f 1 := rfl
    have last : g (Fin.last n) = f (Fin.last (n+1)) := by change f (Fin.last n).succ = _; rw [Fin.succ_last]
    have fresh : point (f 0) ∉ (induced W).walkVertices (point (g 0)) D := by
      intro h
      obtain ⟨x,⟨j,rfl⟩,eq⟩ := dv h
      have H := fi (point_injective eq)
      change j.succ = (0:Fin (n+2)) at H
      have eq' : j.val+1=0 := congrArg Fin.val H
      omega
    have hpath : (induced W).IsPath (point (f 0)) (e::D) (point (g (Fin.last n))) := by
      apply Graph.IsPath.cons (w:=point (g 0)) (by simpa [first] using hl) dp fresh
    refine ⟨e::D,by simp [len],last ▸ hpath,?_,?_⟩
    · intro p hp
      rcases Graph.mem_walkVertices_cons (by simpa [first] using hl) hp with h|h
      · exact ⟨f 0,mem_range_self 0,h.symm⟩
      · obtain ⟨x,⟨j,rfl⟩,eq⟩ := dv h
        exact ⟨g j,⟨j.succ,rfl⟩,eq⟩
    · rw [Graph.edgesCover_cons,dc,original_trace_succ,Set.image_union,link_edgeArc_eq hl]

theorem rectangle_actual_arc {s : ℕ} (r : RectangleCrossing s) :
    Schoenflies.IsArcBetween (chart.symm '' r.trace) (point (r.path 0))
      (point (r.path (Fin.last (r.length+1)))) ∧ Schoenflies.IsPolygonal (chart.symm '' r.trace) := by
  obtain ⟨D,hl,hP,hV,hC⟩ := original_path_forward (W := Set.range r.path) r.path r.simple
    (fun i => mem_range_self i) r.edge
  have hD : D ≠ [] := by intro h; rw [h] at hl; simp at hl
  rw [RectangleCrossing.trace,←hC]
  exact ⟨(draw_isDrawing _).path_isArcBetween hP hD,
    (draw_isDrawing _).isPolygonal_edgesCover (fun e _ => edgeArc_polygonal e) hP.isWalk hD⟩

#print axioms original_path_forward
#print axioms rectangle_actual_arc
end KiwiLean.R404.Triangular.SchoenfliesGraph
end
