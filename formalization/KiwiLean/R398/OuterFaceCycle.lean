import KiwiLean.R398.OuterFaceConnected

/-! Native outer-face cycle for the induced finite triangular plane
graph. This closes the shared exterior-envelope input without
supplying any geometric outer-face theorem. -/

namespace KiwiLean.R404.Triangular

open Set Relation Filter SimpleGraph
open scoped Classical
noncomputable section

namespace PlaneCell

private theorem frontier_cycle_of_boundary_walk {U : Set Site} (fU : U.Finite)
    {z : Site} {r : ℕ} (box : U ⊆ boxAround z r) (large : 3 ≤ U.ncard)
    (conn : ConnectedAfterDeletion U) {u : U}
    (p : (boundaryGraph U z r).Walk u u) (pc : p.IsCycle) :
    ∃ C : LatticeCycle, C.vertices ⊆ U ∧ C.trace = frontier (latticeOuterFace U z r) := by
  have hp := pc.three_le_length
  obtain ⟨n,hlen⟩ := Nat.exists_eq_add_one_of_ne_zero (show p.length ≠ 0 by omega)
  let v : Fin (n+2) → Site := fun i => (p.getVert i.val).val
  have close : v (Fin.last (n+1)) = v 0 := by
    simp only [v,Fin.val_last,Fin.val_zero,← hlen,p.getVert_length,p.getVert_zero]
  have simple : Function.Injective (fun i : Fin (n+1) => v i.castSucc) := by
    intro i j h
    have hi : i.val ≤ p.length-1 := by have hi := i.isLt; omega
    have hj : j.val ≤ p.length-1 := by have hj := j.isLt; omega
    exact Fin.ext (pc.getVert_injOn' hi hj (Subtype.ext h))
  have vAdj (i : Fin (n+1)) : (boundaryGraph U z r).Adj (p.getVert i.val) (p.getVert (i.val+1)) :=
    p.adj_getVert_succ (hlen.symm ▸ i.isLt)
  let C : LatticeCycle := ⟨n,v,close,simple,fun i => (boundaryDart_present (vAdj i)).2.2⟩
  refine ⟨C,?_,Subset.antisymm ?_ ?_⟩
  · rintro a ⟨j,rfl⟩
    exact (p.getVert j.val).property
  · intro x hx
    obtain ⟨e,he⟩ := mem_iUnion.mp hx
    obtain ⟨i,_,hEq⟩ := Finset.mem_image.mp e.property
    have hf : BoundaryDart U z r (C.vertex i.castSucc) (C.vertex i.succ) := vAdj i
    have ee := congrArg (fun ab : Site×Site => edgeImage ab.1 ab.2) hEq
    exact boundaryDart_subset_frontier hf (ee.symm ▸ he)
  · intro x hx
    obtain ⟨a,b,hab,hx'⟩ := (frontier_iff_boundaryDart fU conn large).mp hx
    obtain ⟨a',b',rfl,rfl,hadj⟩ := every_boundaryDart_on_cycle pc fU conn large box hab
    obtain ⟨k,hk,hE⟩ := (p.mk_mem_edges_iff_exists).mp (Walk.adj_toSubgraph_iff_mem_edges.mp hadj)
    let i : Fin (n+1) := ⟨k,hlen ▸ hk⟩
    have eC : (C.vertex i.castSucc,C.vertex i.succ) ∈ C.edges :=
      Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    refine mem_iUnion.mpr ⟨⟨(C.vertex i.castSucc,C.vertex i.succ),eC⟩,?_⟩
    change x ∈ edgeImage (p.getVert k).val (p.getVert (k+1)).val
    rcases (Sym2.mk_eq_mk_iff (p := (p.getVert k,p.getVert (k+1))) (q := (a',b'))).mp hE with he|he
    · have h₁ : p.getVert k = a' := congrArg Prod.fst he
      have h₂ : p.getVert (k+1) = b' := congrArg Prod.snd he
      rwa [h₁,h₂]
    · have h₁ : p.getVert k = b' := congrArg Prod.fst he
      have h₂ : p.getVert (k+1) = a' := congrArg Prod.snd he
      rw [h₁,h₂,edgeImage_symm]
      exact hx' 

end PlaneCell

/-- Finite biconnected induced triangular plane graphs have a
single simple outer face boundary. The proof uses the checked
two-sided cell winding and finite degree-two boundary graph. -/
theorem simpleOuterFaceBoundary : SimpleOuterFaceBoundary := by
  intro U z r fU sub large conn
  let : Finite U := fU.to_subtype
  obtain ⟨a,b,hab⟩ := PlaneCell.boundaryDart_nonempty fU conn large sub
  have ⟨ha,hb,_⟩ := PlaneCell.boundaryDart_present hab
  let u : U := ⟨a,ha⟩
  let v : U := ⟨b,hb⟩
  let G := PlaneCell.boundaryGraph U z r
  let comp := G.connectedComponentMk u
  have hn : (G.neighborSet u).Nonempty := ⟨v,hab⟩
  have hc : u ∈ comp.supp := (comp.mem_supp_iff u).mpr rfl
  have hcycles := PlaneCell.boundaryGraph_isCycles conn z r
  obtain ⟨p,hp,_⟩ := hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hc hn
  exact PlaneCell.frontier_cycle_of_boundary_walk fU sub large conn p hp

end
end KiwiLean.R404.Triangular
