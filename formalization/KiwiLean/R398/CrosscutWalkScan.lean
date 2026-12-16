import KiwiLean.R398.CrosscutRibbonClosure
import KiwiLean.R404.TriangularCrosscutGraphWalk

/-! Composition and signed ray counts of actual lattice walks, for
closing a crosscut by a rectangular return outside the slab. -/

namespace KiwiLean.R404.Triangular

open Set Relation Filter SimpleGraph
open scoped Classical
noncomputable section

abbrev latticeWalkGraph : SimpleGraph Site where
  Adj := adjacent
  symm := ⟨fun _ _ h => adjacent_symm h⟩
  loopless := ⟨fun _ h => adjacent_ne h rfl⟩

namespace LatticeWalkGraph

theorem walk_with_support {A : Set Site} {x y : Site} (h : Walk A x y) :
    ∃ p : latticeWalkGraph.Walk x y, ∀ z ∈ p.support, z ∈ A := by
  obtain ⟨hx,h⟩ := h
  induction h with
  | refl => exact ⟨.nil,by simpa using hx⟩
  | @tail b c w e ih =>
    obtain ⟨p,hp⟩ := ih
    have ed : latticeWalkGraph.Adj b c := e.1
    refine ⟨p.concat ed,?_⟩
    intro w hw
    rw [Walk.support_concat,List.mem_append,List.mem_singleton] at hw
    exact hw.elim (hp w) (fun h => h.symm ▸ e.2)

def trace {a b : Site} (p : latticeWalkGraph.Walk a b) : Set Plane :=
  {z | ∃ d ∈ p.darts, z ∈ edgeImage d.fst d.snd}

theorem trace_append {a b c : Site} (p : latticeWalkGraph.Walk a b) (q : latticeWalkGraph.Walk b c) :
    trace (p.append q) = trace p ∪ trace q := by
  ext z
  simp only [trace,Walk.darts_append,mem_ofPred_eq,mem_union,List.mem_append]
  constructor
  · rintro ⟨d,h|h,hd⟩
    · exact Or.inl ⟨d,h,hd⟩
    · exact Or.inr ⟨d,h,hd⟩
  · rintro (⟨d,h,hd⟩ | ⟨d,h,hd⟩)
    · exact ⟨d,Or.inl h,hd⟩
    · exact ⟨d,Or.inr h,hd⟩

theorem trace_of_edge {a b : Site} (h : latticeWalkGraph.Adj a b) : trace h.toWalk = edgeImage a b := by
  ext z
  simp [trace,Walk.darts]

def loop {a : Site} (p : latticeWalkGraph.Walk a a) : DartLoop where
  length := p.length
  vertex i := p.getVert i.val
  closes := by simp
  next i := p.adj_getVert_succ i.isLt

theorem loop_trace {a : Site} (p : latticeWalkGraph.Walk a a) :
    (loop p).trace = trace p := by
  ext z
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    have H : i.val < p.darts.length := by simpa [loop] using i.isLt
    refine ⟨p.darts[i.val],List.getElem_mem H,?_⟩
    rw [Walk.darts_getElem_eq_getVert]
    exact hi
  · rintro ⟨d,hd,hz⟩
    obtain ⟨i,hi,h⟩ := List.mem_iff_getElem.mp hd
    refine mem_iUnion.mpr ⟨⟨i,by simpa [loop] using hi⟩,?_⟩
    rw [Walk.darts_getElem_eq_getVert] at h
    change z ∈ edgeImage (p.getVert i) (p.getVert (i+1))
    simpa only [← h] using hz

def scan {a b : Site} (p : latticeWalkGraph.Walk a b) (x y : ℤ) : ℤ :=
  (p.darts.map (fun d => DartLoop.lowerRay x y d.fst d.snd)).sum

theorem scan_append {a b c : Site} (p : latticeWalkGraph.Walk a b) (q : latticeWalkGraph.Walk b c)
    (x y : ℤ) : scan (p.append q) x y = scan p x y + scan q x y := by
  simp [scan,Walk.darts_append]

theorem loop_scan {a : Site} (p : latticeWalkGraph.Walk a a) (x y : ℤ) :
    (loop p).lowerWinding x y = scan p x y := by
  unfold DartLoop.lowerWinding scan
  have ee : ∑ i : Fin (loop p).length, DartLoop.lowerRay x y ((loop p).vertex i.castSucc) ((loop p).vertex i.succ)
      = ∑ i : Fin p.darts.length, DartLoop.lowerRay x y (p.darts[i.val]).fst (p.darts[i.val]).snd := by
    refine Finset.sum_bij (fun i _ => ⟨i.val,by simpa [loop] using i.isLt⟩) (by simp) ?_ ?_ ?_
    · intro i _ j _ e
      exact Fin.ext (congrArg (fun z : Fin p.darts.length => z.val) e)
    · intro j _
      exact ⟨⟨j.val,by simpa [loop] using j.isLt⟩,Finset.mem_univ _,Fin.ext rfl⟩
    · intro i _
      rw [Walk.darts_getElem_eq_getVert]
      rfl
  rw [ee]
  symm
  rw [← List.ofFn_getElem_eq_map,List.sum_ofFn]

theorem scan_eq_potential {a b : Site} (p : latticeWalkGraph.Walk a b)
    (x y : ℤ) (g : Site → ℤ)
    (h : ∀ d ∈ p.darts, DartLoop.lowerRay x y d.fst d.snd = g d.snd - g d.fst) :
    scan p x y = g b - g a := by
  induction p with
  | nil => simp [scan,Walk.darts]
  | @cons a v b e p ih =>
    have head := h ⟨(a,v),e⟩ (by simp [Walk.darts_cons])
    have rest := ih (fun d hd => h d (by simp [Walk.darts_cons,hd]))
    change DartLoop.lowerRay x y a v = g v - g a at head
    simp only [scan,Walk.darts_cons,List.map_cons,List.sum_cons] at ⊢
    change DartLoop.lowerRay x y a v + scan p x y = _
    rw [head,rest]
    ring

theorem scan_eq_zero_of_darts {a b : Site} (p : latticeWalkGraph.Walk a b)
    (x y : ℤ) (h : ∀ d ∈ p.darts, DartLoop.lowerRay x y d.fst d.snd = 0) : scan p x y = 0 :=
  (scan_eq_potential p x y (fun _ => 0) (by simpa using h)).trans (by norm_num)

private theorem lowerRay_vertical {a b : Site} (e : adjacent a b)
    (h : a.1=b.1) {x y : ℤ} (hx : a.1 ≤ x) :
    DartLoop.lowerRay x y a b = DartLoop.mark (y < b.2) - DartLoop.mark (y < a.2) := by
  have hh : b.2=a.2+1 ∨ a.2=b.2+1 := by
    rcases e with e|e|e
    · have h₀ : b.1-a.1 = 0 := by omega
      simp [h₀] at e
    · rcases abs_choice (b.2-a.2) with H|H <;> omega
    · have h₀ : b.1-a.1 = 0 := by omega
      simp [h₀] at e
  have hx' : b.1 ≤ x := h ▸ hx
  unfold DartLoop.lowerRay DartLoop.rise DartLoop.mark
  simp only [hx,hx',and_true]
  split_ifs <;> omega

theorem scan_of_vertical {a b : Site} (p : latticeWalkGraph.Walk a b) {c : ℤ}
    (h : ∀ z ∈ p.support, z.1 = c) {x y : ℤ} (hx : c ≤ x) :
    scan p x y = DartLoop.mark (y<b.2) - DartLoop.mark (y<a.2) :=
  scan_eq_potential p x y (fun v => DartLoop.mark (y<v.2))
    (fun d hd => lowerRay_vertical d.adj
      ((h _ (p.dart_fst_mem_support_of_mem_darts hd)).trans (h _ (p.dart_snd_mem_support_of_mem_darts hd)).symm)
      (by rw [h _ (p.dart_fst_mem_support_of_mem_darts hd)]; exact hx))

theorem scan_of_right {a b : Site} (p : latticeWalkGraph.Walk a b) {x y : ℤ}
    (h : ∀ z ∈ p.support, x < z.1) : scan p x y = 0 := by
  apply scan_eq_zero_of_darts
  intro d hd
  have h₁ := (h _ (p.dart_fst_mem_support_of_mem_darts hd)).not_ge
  have h₂ := (h _ (p.dart_snd_mem_support_of_mem_darts hd)).not_ge
  simp [DartLoop.lowerRay,DartLoop.mark,h₁,h₂]

theorem scan_of_horizontal {a b : Site} (p : latticeWalkGraph.Walk a b) {c x y : ℤ}
    (h : ∀ z ∈ p.support, z.2 = c) : scan p x y = 0 := by
  apply scan_eq_zero_of_darts
  intro d hd
  have he := (h _ (p.dart_fst_mem_support_of_mem_darts hd)).trans (h _ (p.dart_snd_mem_support_of_mem_darts hd)).symm
  have h₁ : ¬DartLoop.rise y d.fst d.snd := by unfold DartLoop.rise; omega
  have h₂ : ¬DartLoop.rise y d.snd d.fst := by unfold DartLoop.rise; omega
  simp [DartLoop.lowerRay,DartLoop.mark,h₁,h₂]

theorem scan_of_below {a b : Site} (p : latticeWalkGraph.Walk a b) {x y : ℤ}
    (h : ∀ z ∈ p.support, z.2 ≤ y) : scan p x y = 0 := by
  apply scan_eq_zero_of_darts
  intro d hd
  have ha := h _ (p.dart_fst_mem_support_of_mem_darts hd)
  have hb := h _ (p.dart_snd_mem_support_of_mem_darts hd)
  have h₁ : ¬DartLoop.rise y d.fst d.snd := by unfold DartLoop.rise; omega
  have h₂ : ¬DartLoop.rise y d.snd d.fst := by unfold DartLoop.rise; omega
  simp [DartLoop.lowerRay,DartLoop.mark,h₁,h₂]

theorem scan_of_above {a b : Site} (p : latticeWalkGraph.Walk a b) {x y : ℤ}
    (h : ∀ z ∈ p.support, y < z.2) : scan p x y = 0 := by
  apply scan_eq_zero_of_darts
  intro d hd
  have ha := h _ (p.dart_fst_mem_support_of_mem_darts hd)
  have hb := h _ (p.dart_snd_mem_support_of_mem_darts hd)
  have h₁ : ¬DartLoop.rise y d.fst d.snd := by unfold DartLoop.rise; omega
  have h₂ : ¬DartLoop.rise y d.snd d.fst := by unfold DartLoop.rise; omega
  simp [DartLoop.lowerRay,DartLoop.mark,h₁,h₂]

theorem trace_subset_of_edges {a b : Site} (p : latticeWalkGraph.Walk a b) {S : Set Plane}
    (h : ∀ d ∈ p.darts, edgeImage d.fst d.snd ⊆ S) : trace p ⊆ S := by
  rintro z ⟨d,hd,hz⟩
  exact h d hd hz

theorem trace_subset_convex_of_support {a b : Site} (p : latticeWalkGraph.Walk a b) {S : Set Plane}
    (hc : Convex ℝ S) (h : ∀ z ∈ p.support, sitePoint z ∈ S) : trace p ⊆ S := by
  apply trace_subset_of_edges
  intro d hd
  rintro z ⟨t,ht,rfl⟩
  have hh := hc (h _ (p.dart_fst_mem_support_of_mem_darts hd)) (h _ (p.dart_snd_mem_support_of_mem_darts hd))
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have eq : ((1-t) • sitePoint d.fst + t • sitePoint d.snd) = edgePoint d.fst d.snd t := by
    apply Prod.ext <;> simp [sitePoint,edgePoint] <;> ring
  exact eq ▸ hh

private theorem induced_adj_lattice {U : Set Site} {a b : U}
    (h : (siteInducedGraph U).Adj a b) : latticeWalkGraph.Adj a.val b.val := h

private def crossingHom {s : ℕ} (r : RectangleCrossing s) :
    siteInducedGraph r.vertices →g latticeWalkGraph := ⟨Subtype.val,induced_adj_lattice⟩

private def rawCrossing {s : ℕ} (r : RectangleCrossing s) :=
  (r.graphWalk (U := r.vertices) Subset.rfl).map (crossingHom r)

private theorem rawCrossing_start {s : ℕ} (r : RectangleCrossing s) :
    crossingHom r ((r.supportList (U := r.vertices) Subset.rfl).head (r.supportList_ne_nil Subset.rfl))
      = r.path 0 := by
  have hh := r.graphWalk_getVert (U := r.vertices) Subset.rfl 0 (by omega)
  rw [Walk.getVert_zero] at hh
  exact hh

private theorem rawCrossing_end {s : ℕ} (r : RectangleCrossing s) :
    crossingHom r ((r.supportList (U := r.vertices) Subset.rfl).getLast (r.supportList_ne_nil Subset.rfl))
      = r.path (Fin.last (r.length+1)) := by
  let p := r.graphWalk (U := r.vertices) Subset.rfl
  have hh := r.graphWalk_getVert (U := r.vertices) Subset.rfl (r.length+1) (by omega)
  have he : (p.getVert (r.length+1)).val = ((r.supportList (U := r.vertices) Subset.rfl).getLast (r.supportList_ne_nil Subset.rfl)).val := by
    rw [← r.graphWalk_length (U := r.vertices) Subset.rfl]
    exact congrArg Subtype.val p.getVert_length
  exact he.symm.trans hh

def ofCrossing {s : ℕ} (r : RectangleCrossing s) :
    latticeWalkGraph.Walk (r.path 0) (r.path (Fin.last (r.length+1))) :=
  (rawCrossing r).copy (rawCrossing_start r) (rawCrossing_end r)

private theorem darts_ofCrossing {s : ℕ} (r : RectangleCrossing s) :
    (ofCrossing r).darts = (r.graphWalk (U := r.vertices) Subset.rfl).darts.map (crossingHom r).mapDart :=
  (Walk.darts_copy (rawCrossing r) (rawCrossing_start r) (rawCrossing_end r)).trans (Walk.darts_map _ _)

private theorem support_ofCrossing_aux {s : ℕ} (r : RectangleCrossing s) :
    (ofCrossing r).support =
      (r.graphWalk (U := r.vertices) Subset.rfl).support.map (crossingHom r) :=
  (Walk.support_copy (rawCrossing r) (rawCrossing_start r) (rawCrossing_end r)).trans (Walk.support_map _ _)

theorem trace_ofCrossing {s : ℕ} (r : RectangleCrossing s) : trace (ofCrossing r) = r.trace := by
  rw [← r.graphWalkTrace_graphWalk (U := r.vertices) Subset.rfl]
  ext z
  unfold trace graphWalkTrace
  simp only [mem_ofPred_eq,darts_ofCrossing,List.mem_map]
  constructor
  · rintro ⟨_,⟨d,hd,rfl⟩,hz⟩
    exact ⟨d,hd,hz⟩
  · rintro ⟨d,hd,hz⟩
    exact ⟨_,⟨d,hd,rfl⟩,hz⟩

theorem support_ofCrossing {s : ℕ} (r : RectangleCrossing s) :
    ∀ x ∈ (ofCrossing r).support, x ∈ attachmentRectangle s := by
  intro x hx
  rw [support_ofCrossing_aux,List.mem_map] at hx
  obtain ⟨y,_,rfl⟩ := hx
  obtain ⟨i,hi⟩ := y.property
  change y.val ∈ attachmentRectangle s
  exact hi ▸ r.inside i

end LatticeWalkGraph

end
end KiwiLean.R404.Triangular
