import KiwiLean.Wave5_7.WheelCount

namespace KiwiLean.Wave5_7
open SimpleGraph

def radialWalk {d : ℕ} (i : Fin (8*d)) (q : Fin d) : (wheel d).Walk (hub d) (spoke i q) :=
  if h : q.val = 0 then Walk.cons (Or.inl (WheelStep.start i q h)) Walk.nil
  else
    let r : Fin d := ⟨q.val-1, by have H := q.isLt; omega⟩
    (radialWalk i r).concat (Or.inl (WheelStep.radial i r q (by dsimp [r]; omega)))
termination_by q.val
decreasing_by omega

theorem radialWalk_length {d : ℕ} (i : Fin (8*d)) (q : Fin d) :
    (radialWalk i q).length = q.val + 1 := by
  rw [radialWalk]
  split
  · rename_i h
    simp [Walk.length,h]
  · rename_i h
    dsimp only
    erw [Walk.length_concat,radialWalk_length]
    change q.val - 1 + 1 + 1 = q.val + 1
    omega
termination_by q.val
decreasing_by simp_wf; omega

def wheelCross {d : ℕ} (hd : 0 < d) (i : Fin (8*d)) :
    (wheel d).Walk (rimVertex hd i) (rimVertex hd (opposite i)) :=
  (radialWalk i ⟨d-1, by omega⟩).reverse.append (radialWalk (opposite i) ⟨d-1, by omega⟩)

theorem wheelCross_length {d : ℕ} (hd : 0 < d) (i : Fin (8*d)) :
    (wheelCross hd i).length = 2*d := by
  unfold wheelCross rimVertex
  erw [Walk.length_append, Walk.length_reverse, radialWalk_length, radialWalk_length]
  change d - 1 + 1 + (d - 1 + 1) = 2*d
  omega

theorem walk_edge_witness {V : Type*} [Finite V] {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) : ∃ K : SimpleGraph V, K ≤ G ∧
      (∃ hfin : Fintype K.edgeSet, (@SimpleGraph.edgeFinset _ K hfin).card ≤ p.length) ∧
      K.Reachable a b := by
  classical
  let K := p.toSubgraph.spanningCoe
  let hi : Fintype K.edgeSet := Fintype.ofFinite _
  refine ⟨K, p.toSubgraph.spanningCoe_le, ⟨hi, ?_⟩, ?_⟩
  · have H : K.edgeFinset = p.edges.toFinset := by
      ext e
      simp [K,Walk.edgeSet_toSubgraph]
    rw [H,← Walk.length_edges p]
    exact List.toFinset_card_le _
  · let f : p.toSubgraph.coe →g K := ⟨Subtype.val, fun h => h⟩
    exact ⟨p.mapToSubgraph.map f⟩

/-- Subgraphs preserving every two-terminal minimum of the wheel need
quadratically many edges, with no supplied assumption on the optimum. -/
theorem wheel_quadratic_lower {d : ℕ} (hd : 0 < d)
    (H : SimpleGraph (WheelV d)) [Fintype H.edgeSet] (hle : H ≤ wheel d)
    (hPres : ∀ i (K : SimpleGraph (WheelV d)) (_hK : K ≤ wheel d)
      (hKi : Fintype K.edgeSet),
      K.Reachable (rimVertex hd i) (rimVertex hd (opposite i)) →
      ∃ J : SimpleGraph (WheelV d), J ≤ H ∧
        (∃ hJi : Fintype J.edgeSet,
          (@SimpleGraph.edgeFinset _ J hJi).card ≤ (@SimpleGraph.edgeFinset _ K hKi).card) ∧
        J.Reachable (rimVertex hd i) (rimVertex hd (opposite i))) :
    8*d*d ≤ H.edgeFinset.card := by
  apply wheel_forced_edge_count hd H hle
  intro i
  obtain ⟨K,hK,⟨hKi,hC⟩,hr⟩ := walk_edge_witness (wheelCross hd i)
  rw [wheelCross_length] at hC
  obtain ⟨J,hJ,⟨hJi,hCJ⟩,hrJ⟩ := hPres i K hK hKi hr
  exact ⟨J,hJ,⟨hJi, hCJ.trans hC⟩,hrJ⟩

#print axioms wheel_quadratic_lower
end KiwiLean.Wave5_7
