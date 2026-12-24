import KiwiLean.R404.Dec24SchoenfliesLatticePath
import Schoenflies.Graph.CycleJordan

/-! Read back a genuine face boundary cycle as an original simple lattice
cycle. The geometric trace is preserved as a set, not just its vertices. -/
noncomputable section
namespace KiwiLean.R404.Triangular.SchoenfliesGraph
open Set Function Graph
open scoped Classical

theorem cycle_readback {W : Set Site} {u v : DPlane} {e : Edge} {D : List Edge}
    (h : (induced W).IsCycleThrough e u v D) :
    ∃ C : LatticeCycle, C.vertices ⊆ W ∧ chart.symm '' C.trace = Graph.edgesCover draw (e::D) := by
  obtain ⟨f,fi,fs,ft,fv,fl⟩ := path_vertices h.isPath
  have close : (induced W).IsLink e (point (f (Fin.last D.length))) (point (f 0)) := by
    rw [ft,fs]
    exact h.isLink.symm
  let vv : Fin (D.length+2) → Site := Fin.snoc f (f 0)
  have first : vv 0 = f 0 := Fin.snoc_apply_zero _ _
  have last : vv (Fin.last (D.length+1)) = f 0 := Fin.snoc_last _ _
  have prev (j : Fin (D.length+1)) : vv j.castSucc = f j := Fin.snoc_castSucc _ _ _
  have consecutive (j : Fin D.length) : vv j.castSucc.castSucc = f j.castSucc ∧ vv j.castSucc.succ = f j.succ := by
    refine ⟨prev _,?_⟩
    rw [show j.castSucc.succ = j.succ.castSucc from Fin.ext rfl,prev]
  have endEdge : (induced W).IsLink e (point (vv (Fin.last D.length).castSucc))
      (point (vv (Fin.last D.length).succ)) := by
    rw [prev,Fin.succ_last,last]
    exact close
  have middleEdge (j : Fin D.length) : (induced W).IsLink (D.get j)
      (point (vv j.castSucc.castSucc)) (point (vv j.castSucc.succ)) := by
    rw [(consecutive j).1,(consecutive j).2]
    exact fl j
  let C : LatticeCycle := ⟨D.length,vv,last.trans first.symm,
    fun i j he => fi ((prev i).symm.trans (he.trans (prev j))),
    fun i => Fin.lastCases (link_adjacent endEdge) (fun j => link_adjacent (middleEdge j)) i⟩
  have fsite (i : Fin (D.length+1)) : f i ∈ W := by
    have H := Graph.walkVertices_subset_vertexSet h.isPath.left_mem (fv i)
    obtain ⟨a,ha,eq⟩ := H
    exact (point_injective eq) ▸ ha
  have csite : C.vertices ⊆ W := by
    rintro a ⟨i,rfl⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change vv (Fin.last _) ∈ W
      rw [last]; exact fsite 0
    · change vv j.castSucc ∈ W
      rw [prev]; exact fsite j
  refine ⟨C,csite,?_⟩
  have edge_in (i : Fin (D.length+1)) : ∃ k ∈ e::D,
      chart.symm '' edgeImage (vv i.castSucc) (vv i.succ) = Graph.edgeArc draw k := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact ⟨e,List.mem_cons_self, (link_edgeArc_eq endEdge).symm⟩
    · exact ⟨D.get j,List.mem_cons_of_mem _ (List.get_mem _ _), (link_edgeArc_eq (middleEdge j)).symm⟩
  have edge_out (k : Edge) (hk : k ∈ e::D) : ∃ i : Fin (D.length+1),
      Graph.edgeArc draw k = chart.symm '' edgeImage (vv i.castSucc) (vv i.succ) := by
    rcases List.mem_cons.1 hk with rfl|hk
    · exact ⟨Fin.last D.length,link_edgeArc_eq endEdge⟩
    · obtain ⟨i,rfl⟩ := List.mem_iff_get.1 hk
      exact ⟨i.castSucc,link_edgeArc_eq (middleEdge i)⟩
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨a,ha⟩ := mem_iUnion.mp hx
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp a.property
    obtain ⟨k,hk,eqk⟩ := edge_in i
    apply Graph.mem_edgesCover hk
    rw [← eqk]
    exact ⟨x,by simpa only [←eq] using ha,rfl⟩
  · intro hp
    obtain ⟨k,hk,hp⟩ := Graph.mem_edgesCover_iff.mp hp
    obtain ⟨i,hi⟩ := edge_out k hk
    rw [hi] at hp
    obtain ⟨x,hx,rfl⟩ := hp
    refine ⟨x,mem_iUnion.mpr ⟨⟨(vv i.castSucc,vv i.succ),?_⟩,hx⟩,rfl⟩
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

#print axioms cycle_readback
end KiwiLean.R404.Triangular.SchoenfliesGraph
end
