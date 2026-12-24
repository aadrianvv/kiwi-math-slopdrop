import KiwiLean.R398.OuterFaceDegrees
import KiwiLean.R398.OuterFaceBoundary

/-! A connected cycle component of the two-regular boundary graph,
as a directed lattice contour. The unsigned graph cycle certifies
that every edge that it uses has winding jump of magnitude one. -/

namespace KiwiLean.R404.Triangular

open Set Relation Filter SimpleGraph
open scoped Classical
noncomputable section

namespace PlaneCell

variable {U : Set Site} {z : Site} {r : ℕ} {u : U}

def boundaryDartLoop (p : (boundaryGraph U z r).Walk u u) : DartLoop where
  length := p.length
  vertex i := (p.getVert i.val).val
  closes := by simp
  next i := (boundaryDart_present (p.adj_getVert_succ i.isLt)).2.2

theorem boundaryDartLoop_in_U (p : (boundaryGraph U z r).Walk u u) :
    ∀ i, (boundaryDartLoop p).vertex i ∈ U := fun i => (p.getVert i.val).property

theorem boundaryDartLoop_on_boundary (p : (boundaryGraph U z r).Walk u u)
    (i : Fin p.length) :
    BoundaryDart U z r ((boundaryDartLoop p).vertex i.castSucc) ((boundaryDartLoop p).vertex i.succ) :=
  p.adj_getVert_succ i.isLt

def onBoundaryWalk (p : (boundaryGraph U z r).Walk u u) (x : Site) : Prop :=
  ∃ q ∈ p.support, (q : Site) = x

theorem loop_trace_vertex_onWalk {p : (boundaryGraph U z r).Walk u u} {x : Site}
    (h : sitePoint x ∈ (boundaryDartLoop p).trace) : onBoundaryWalk p x := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  have he := (sitePoint_mem_edgeImage_iff ((boundaryDartLoop p).next i)).mp hi
  simp only [mem_insert_iff,mem_singleton_iff] at he
  rcases he with h|h
  · exact ⟨p.getVert i.val,p.getVert_mem_support _,h.symm⟩
  · exact ⟨p.getVert (i.val+1),p.getVert_mem_support _,h.symm⟩

theorem loop_trace_edge_onWalk {p : (boundaryGraph U z r).Walk u u} {a b : Site}
    (e : adjacent a b) (ha : ¬ onBoundaryWalk p a) (hb : ¬ onBoundaryWalk p b) :
    edgeImage a b ⊆ (boundaryDartLoop p).traceᶜ := by
  intro x hx ht
  obtain ⟨i,hi⟩ := mem_iUnion.mp ht
  obtain ⟨w,hw,hw'⟩ := adjacent_edge_images_nonempty_implies_common_site e
    ((boundaryDartLoop p).next i) ⟨x,hx,hi⟩
  have hWalk : onBoundaryWalk p w := by
    refine loop_trace_vertex_onWalk (mem_iUnion.mpr ⟨i,?_⟩)
    exact (sitePoint_mem_edgeImage_iff ((boundaryDartLoop p).next i)).mpr hw'
  simp only [mem_insert_iff,mem_singleton_iff] at hw
  rcases hw with rfl|rfl
  · exact ha hWalk
  · exact hb hWalk

theorem equal_winding_along_noncycle_edge {p : (boundaryGraph U z r).Walk u u} {a b : Site}
    (e : adjacent a b) (ha : ¬ onBoundaryWalk p a) (hb : ¬ onBoundaryWalk p b) :
    planarWinding (boundaryDartLoop p) (sitePoint a) = planarWinding (boundaryDartLoop p) (sitePoint b) := by
  apply planarWinding_eq_of_joined
  apply JoinedIn.ofLine (by unfold edgePoint; fun_prop) (edgePoint_zero a b) (edgePoint_one a b)
  rintro x ⟨t,ht,rfl⟩
  exact loop_trace_edge_onWalk e ha hb ⟨t,ht,rfl⟩

theorem cycle_edge_of_boundary_at_mem {p : (boundaryGraph U z r).Walk u u}
    (pc : p.IsCycle) (fU : U.Finite) (conn : ConnectedAfterDeletion U)
    {a b : U} (ha : a ∈ p.support) (h : BoundaryDart U z r a.val b.val) :
    p.toSubgraph.Adj a b := by
  let : Finite U := fU.to_subtype
  let : Fintype U := Fintype.ofFinite U
  exact (pc.adj_toSubgraph_iff_of_isCycles (boundaryGraph_isCycles conn z r)
    (p.mem_verts_toSubgraph.mpr ha) b).mpr h

theorem onBoundaryWalk_of_boundary {p : (boundaryGraph U z r).Walk u u}
    (pc : p.IsCycle) (fU : U.Finite) (conn : ConnectedAfterDeletion U)
    {a b : Site} (ha : onBoundaryWalk p a) (h : BoundaryDart U z r a b) :
    onBoundaryWalk p b := by
  obtain ⟨q,hq,rfl⟩ := ha
  have hb : b ∈ U := (boundaryDart_present h).2.1
  have he := cycle_edge_of_boundary_at_mem (b := ⟨b,hb⟩) pc fU conn hq h
  exact ⟨⟨b,hb⟩,Walk.mem_support_of_adj_toSubgraph he.symm,rfl⟩

theorem exists_boundary_edge_at_onWalk {p : (boundaryGraph U z r).Walk u u}
    (pc : p.IsCycle) {a : Site} (ha : onBoundaryWalk p a) :
    ∃ b : Site, BoundaryDart U z r a b := by
  obtain ⟨x,hx,rfl⟩ := ha
  have hs := pc.ncard_neighborSet_toSubgraph_eq_two hx
  obtain ⟨y,hy⟩ := Set.nonempty_of_ncard_ne_zero (show (p.toSubgraph.neighborSet x).ncard ≠ 0 from
    hs ▸ (by decide : (2:ℕ) ≠ 0))
  exact ⟨y.val,p.toSubgraph.adj_sub hy⟩

theorem loop_flux_zero_if_not_boundary (p : (boundaryGraph U z r).Walk u u)
    {a b : Site} (h : ¬ BoundaryDart U z r a b) : (boundaryDartLoop p).flux a b = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  unfold DartLoop.directedFlux
  have e := boundaryDartLoop_on_boundary p i
  have h₁ : ¬ ((boundaryDartLoop p).vertex i.castSucc=a ∧ (boundaryDartLoop p).vertex i.succ=b) :=
    fun h' => h (h'.1 ▸ h'.2 ▸ e)
  have h₂ : ¬ ((boundaryDartLoop p).vertex i.succ=a ∧ (boundaryDartLoop p).vertex i.castSucc=b) :=
    fun h' => h (boundaryDart_symm.mp (h'.1 ▸ h'.2 ▸ e))
  simp [DartLoop.mark,h₁,h₂]

private theorem loop_edge_idx_inj {p : (boundaryGraph U z r).Walk u u} (pc : p.IsCycle) :
    Function.Injective (fun i : Fin p.length => s(p.getVert i.val,p.getVert (i.val+1))) := by
  intro i j hh
  have h₁ : i.val < p.edges.length := p.length_edges.symm ▸ i.isLt
  have h₂ : j.val < p.edges.length := p.length_edges.symm ▸ j.isLt
  change s(p.getVert i.val,p.getVert (i.val+1)) = s(p.getVert j.val,p.getVert (j.val+1)) at hh
  rw [← Walk.getElem_edges h₁,← Walk.getElem_edges h₂] at hh
  exact Fin.ext (pc.isTrail.edges_nodup.getElem_inj_iff.mp hh)

theorem loop_flux_ne_zero_of_cycle_edge {p : (boundaryGraph U z r).Walk u u} (pc : p.IsCycle)
    {a b : U} (h : p.toSubgraph.Adj a b) : (boundaryDartLoop p).flux a.val b.val ≠ 0 := by
  have he := Walk.adj_toSubgraph_iff_mem_edges.mp h
  obtain ⟨k,hk,hE⟩ := (p.mk_mem_edges_iff_exists).mp he
  let i : Fin p.length := ⟨k,hk⟩
  let C := boundaryDartLoop p
  have hC (j : Fin p.length) : C.vertex j.castSucc = (p.getVert j.val).val := rfl
  have hD (j : Fin p.length) : C.vertex j.succ = (p.getVert (j.val+1)).val := rfl
  have how (j : Fin p.length) (hj : j ≠ i) :
      DartLoop.directedFlux a.val b.val (C.vertex j.castSucc) (C.vertex j.succ) = 0 := by
    rw [hC,hD]
    unfold DartLoop.directedFlux
    have H (H : s(p.getVert j.val,p.getVert (j.val+1)) = s(a,b)) : False :=
      hj (loop_edge_idx_inj pc (H.trans hE.symm))
    have no₁ : ¬ ((p.getVert j.val).val = a.val ∧ (p.getVert (j.val+1)).val = b.val) := by
      intro hh
      exact H (by rw [Subtype.ext hh.1,Subtype.ext hh.2])
    have no₂ : ¬ ((p.getVert (j.val+1)).val = a.val ∧ (p.getVert j.val).val = b.val) := by
      intro hh
      exact H (by rw [Subtype.ext hh.1,Subtype.ext hh.2,Sym2.eq_swap])
    simp [DartLoop.mark,no₁,no₂]
  unfold DartLoop.flux
  change (∑ j : Fin p.length, DartLoop.directedFlux a.val b.val (C.vertex j.castSucc) (C.vertex j.succ)) ≠ 0
  rw [Finset.sum_eq_single i (fun j _ h => how j h) (by simp)]
  rw [hC,hD]
  have ne : a.val ≠ b.val := fun h' => (p.toSubgraph.adj_sub h).ne (Subtype.ext h')
  rcases (Sym2.mk_eq_mk_iff (p := (p.getVert k,p.getVert (k+1))) (q := (a,b))).mp hE with he|he
  · have h₁ : p.getVert i.val = a := congrArg Prod.fst he
    have h₂ : p.getVert (i.val+1) = b := congrArg Prod.snd he
    rw [h₁,h₂]
    simp [DartLoop.directedFlux,DartLoop.mark,ne.symm]
  · have h₁ : p.getVert i.val = b := congrArg Prod.fst he
    have h₂ : p.getVert (i.val+1) = a := congrArg Prod.snd he
    rw [h₁,h₂]
    simp [DartLoop.directedFlux,DartLoop.mark,ne.symm]

end PlaneCell

end
end KiwiLean.R404.Triangular
