import KiwiLean.R404.Dec24SchoenfliesLatticeConnected
import Schoenflies.Graph.Cycle

/-! Read back a simple abstract graph path as its original lattice site
sequence, preserving the actual edge labels and all visited vertices. -/
noncomputable section
namespace KiwiLean.R404.Triangular.SchoenfliesGraph
open Set Function Graph
open scoped Classical

theorem path_vertices {W : Set Site} {u v : DPlane} {D : List Edge}
    (h : (induced W).IsPath u D v) :
    ∃ f : Fin (D.length+1) → Site, Injective f ∧
      point (f 0) = u ∧ point (f (Fin.last D.length)) = v ∧
      (∀ i, point (f i) ∈ (induced W).walkVertices u D) ∧
      (∀ i : Fin D.length, (induced W).IsLink (D.get i) (point (f i.castSucc)) (point (f i.succ))) := by
  induction h with
  | nil hx =>
    obtain ⟨a,ha,rfl⟩ := hx
    refine ⟨fun _ => a,fun i j _ => Fin.ext (by have hi : i.val < 1 := i.isLt; have hj : j.val < 1 := j.isLt; omega),rfl,rfl,?_,?_⟩
    · intro i; exact Graph.mem_walkVertices_self
    · intro i; exact Fin.elim0 i
  | @cons u w v e D hl hD fresh ih =>
    obtain ⟨a,ha,rfl⟩ := hl.left_mem
    obtain ⟨g,gi,gs,gt,gv,ge⟩ := ih
    let f : Fin ((e::D).length+1) → Site := Fin.cons a g
    have af : a ∉ Set.range g := by
      rintro ⟨i,hi⟩
      exact fresh (hi ▸ gv i)
    refine ⟨f,Fin.cons_injective_of_injective af gi,?_,?_,?_,?_⟩
    · simp [f]
    · simpa [f,Fin.cons_last] using gt
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [f] using (Graph.mem_walkVertices_self (G:=induced W) (u:=point a) (W:=e::D))
      · simpa [f] using Graph.mem_walkVertices_cons_of_mem hl (gv j)
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [f,gs] using hl
      · simpa [f] using ge j

theorem link_adjacent {W : Set Site} {e : Edge} {a b : Site}
    (h : (induced W).IsLink e (point a) (point b)) : adjacent a b := by
  rcases h with ⟨hv,⟨ha,hb⟩|⟨ha,hb⟩⟩
  · rw [point_injective ha,point_injective hb]
    exact hv.2.2.1
  · rw [point_injective ha,point_injective hb]
    exact adjacent_symm hv.2.2.1

theorem link_edgeArc_eq {W : Set Site} {e : Edge} {a b : Site}
    (h : (induced W).IsLink e (point a) (point b)) :
    Graph.edgeArc draw e = chart.symm '' edgeImage a b := by
  rw [edgeArc_eq]
  rcases h with ⟨hv,⟨ha,hb⟩|⟨ha,hb⟩⟩
  · rw [point_injective ha,point_injective hb]
  · rw [point_injective ha,point_injective hb,edgeImage_symm]

#print axioms path_vertices
#print axioms link_edgeArc_eq
end KiwiLean.R404.Triangular.SchoenfliesGraph
end
