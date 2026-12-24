import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Fin

/-! Detours and the three-position neighborhood bound for an actual shortest
walk, independent of heavy clusters or electrical-network constructions. -/
namespace KiwiLean.S0007
noncomputable section
open Finset
section Geodesic
variable {V : Type*} {G : SimpleGraph V} {s t : V}

theorem shortest_detour (p : G.Walk s t) (hp : p.length=G.dist s t)
    (i j : ℕ) (hj : j≤p.length) (q : G.Walk (p.getVert i) (p.getVert j)) :
    j ≤ i + q.length := by
  have h := G.dist_le (((p.take i).append q).append (p.drop j))
  rw [← hp] at h
  simp only [SimpleGraph.Walk.length_append,SimpleGraph.Walk.take_length,
    SimpleGraph.Walk.drop_length] at h
  omega

theorem shortest_no_chord (p : G.Walk s t) (hp : p.length=G.dist s t)
    (i j : ℕ) (hj : j≤p.length) (h : G.Adj (p.getVert i) (p.getVert j)) :
    j ≤ i + 1 := by
  simpa using shortest_detour p hp i j hj (.cons h .nil)

theorem shortest_neighborhood_width (p : G.Walk s t) (hp : p.length=G.dist s t)
    (z : V) (i j : ℕ) (hj : j≤p.length) (hi' : G.Adj z (p.getVert i))
    (hj' : G.Adj z (p.getVert j)) : j ≤ i + 2 := by
  simpa using shortest_detour p hp i j hj (.cons hi'.symm (.cons hj' .nil))

theorem shortest_neighborhood_card [DecidableRel G.Adj] (p : G.Walk s t)
    (hp : p.length=G.dist s t) (z : V) :
    (univ.filter fun i : Fin (p.length+1) ↦ G.Adj z (p.getVert i)).card≤3 := by
  classical
  let S := univ.filter fun i : Fin (p.length+1) ↦ G.Adj z (p.getVert i)
  change S.card≤3
  by_cases hn : S.Nonempty
  · let k := S.min' hn
    have hk : k ∈ S := S.min'_mem hn
    have hbound (i : S) : k.val ≤ i.val.val ∧ i.val.val ≤ k.val+2 := by
      refine ⟨Finset.min'_le _ _ i.property,?_⟩
      exact shortest_neighborhood_width p hp z k.val i.val.val (by have := i.val.isLt; omega)
        (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp i.property).2
    let f : S → Fin 3 := fun i ↦ ⟨i.val.val-k.val,by have := hbound i; omega⟩
    have hf : Function.Injective f := by
      intro i j h
      have hh := congrArg Fin.val h
      change i.val.val-k.val = j.val.val-k.val at hh
      apply Subtype.ext; apply Fin.ext
      have := hbound i; have := hbound j
      omega
    simpa using Fintype.card_le_of_injective f hf
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

end Geodesic
#print axioms shortest_neighborhood_card
end
end KiwiLean.S0007
