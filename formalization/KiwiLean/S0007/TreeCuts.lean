import KiwiLean.S0007.ComponentResistances
import KiwiLean.S0007.ShapeComparisons

/-! The tree-cut identity behind the sharp global bound in the S0007
asymptotic-maximum companion. Heavy cluster masses can be arbitrary real
weights: counting tree distances is the same as summing products of cut
masses over the tree's edges. -/
open scoped BigOperators
open Finset
namespace KiwiLean.S0007
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- At most two components result from deleting an edge of a connected graph.
Every vertex reaches at least one of the endpoints, even if the designated
edge was a bridge. -/
private lemma reaches_either_end (G : SimpleGraph V) (hc : G.Connected) (a b z : V) :
    let H := G.deleteEdges {s(a,b)}
    H.Reachable a z ∨ H.Reachable b z := by
  let H := G.deleteEdges {s(a,b)}
  have h := (G.reachable_iff_reflTransGen a z).1 (hc a z)
  induction h with
  | refl => exact Or.inl SimpleGraph.Reachable.rfl
  | @tail x y _ e ih =>
    by_cases hxy : s(x,y)=s(a,b)
    · rcases Sym2.eq_iff.mp hxy with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact Or.inr SimpleGraph.Reachable.rfl
      · exact Or.inl SimpleGraph.Reachable.rfl
    · have h' : H.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨e,by simpa using hxy⟩
      exact ih.imp (fun hx ↦ hx.trans h'.reachable) (fun hx ↦ hx.trans h'.reachable)

def rootSide (G : SimpleGraph V) (r : V) (e : Sym2 V) : Finset V := by
  classical
  exact univ.filter ((G.deleteEdges {e}).Reachable r)

omit [DecidableEq V] in
private lemma side_mem (G : SimpleGraph V) (r x : V) (e : Sym2 V) :
    x∈rootSide G r e ↔ (G.deleteEdges {e}).Reachable r x := by classical simp [rootSide]

private lemma separated_iff_sides (G : SimpleGraph V) (hc : G.Connected) (r i j : V) (e : Sym2 V) :
    ¬ (G.deleteEdges {e}).Reachable i j ↔
      (i∈rootSide G r e ∧ j∉rootSide G r e) ∨ (i∉rootSide G r e ∧ j∈rootSide G r e) := by
  obtain ⟨a,b⟩ := e
  let H := G.deleteEdges {s(a,b)}
  simp only [side_mem]
  change ¬H.Reachable i j ↔ (H.Reachable r i ∧ ¬H.Reachable r j) ∨
    (¬H.Reachable r i ∧ H.Reachable r j)
  have both (hi : ¬H.Reachable r i) (hj : ¬H.Reachable r j) : H.Reachable i j := by
    rcases reaches_either_end G hc a b r with h|h
    · have ai : ¬ H.Reachable a i := fun ha ↦ hi (h.symm.trans ha)
      have aj : ¬ H.Reachable a j := fun ha ↦ hj (h.symm.trans ha)
      exact ((reaches_either_end G hc a b i).resolve_left ai).symm.trans
        ((reaches_either_end G hc a b j).resolve_left aj)
    · have bi : ¬ H.Reachable b i := fun hb ↦ hi (h.symm.trans hb)
      have bj : ¬ H.Reachable b j := fun hb ↦ hj (h.symm.trans hb)
      exact ((reaches_either_end G hc a b i).resolve_right bi).symm.trans
        ((reaches_either_end G hc a b j).resolve_right bj)
  constructor
  · intro hn
    by_cases hi : H.Reachable r i <;> by_cases hj : H.Reachable r j
    · exact (hn (hi.symm.trans hj)).elim
    · exact Or.inl ⟨hi,hj⟩
    · exact Or.inr ⟨hi,hj⟩
    · exact (hn (both hi hj)).elim
  · rintro (⟨hi,hj⟩|⟨hi,hj⟩) hij
    · exact hj (hi.trans hij)
    · exact hi (hj.trans hij.symm)

def crossIndicator (L : Finset V) (i j : V) : ℝ :=
  if (i∈L ∧ j∉L) ∨ (i∉L ∧ j∈L) then 1 else 0

/-- A tree distance counts exactly the edge cuts separating its endpoints. -/
theorem tree_distance_cuts (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (r i j : V) :
    (G.dist i j : ℝ) = ∑ e ∈ G.edgeFinset, crossIndicator (rootSide G r e) i j := by
  classical
  obtain ⟨p,hp,hlen⟩ := hT.connected.exists_path_of_dist i j
  have hpiff (e : Sym2 V) : e∈p.edges ↔ ¬ (G.deleteEdges {e}).Reachable i j := by
    refine ⟨?_,fun h ↦ p.mem_edges_of_not_reachable_deleteEdges h⟩
    intro he hr
    obtain ⟨a,b⟩ := e
    obtain ⟨q,hq⟩ := G.reachable_deleteEdges_iff_exists_walk.mp hr
    have hu := (hT.isAcyclic.subsingleton_path i j).elim q.toPath ⟨p,hp⟩
    apply hq
    apply q.edges_toPath_subset_edges
    rwa [hu]
  have hmask (e : Sym2 V) : crossIndicator (rootSide G r e) i j =
      (if e∈p.edges then (1:ℝ) else 0) := by
    unfold crossIndicator
    simp only [hpiff,separated_iff_sides G hT.connected r i j]
  have hset : G.edgeFinset.filter (fun e ↦ e∈p.edges)=p.edges.toFinset := by
    ext e
    simp only [Finset.mem_filter,List.mem_toFinset,SimpleGraph.mem_edgeFinset]
    exact ⟨And.right,fun he ↦ ⟨p.edges_subset_edgeSet he,he⟩⟩
  simp_rw [hmask]
  simp [hset,List.toFinset_card_of_nodup hp.isTrail.edges_nodup,hlen]

lemma cross_weight_sum (d : V → ℝ) (L : Finset V) :
    weightSum d d (crossIndicator L)=2*massOn d L*massOn d Lᶜ := by
  have point (i j : V) : d i*d j*crossIndicator L i j =
      onSet d L i*onSet d Lᶜ j + onSet d Lᶜ i*onSet d L j := by
    by_cases hi : i∈L <;> by_cases hj : j∈L <;>
      simp [crossIndicator,onSet,hi,hj]
  unfold weightSum
  simp_rw [point, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [← Finset.sum_mul]
  unfold massOn weightMass
  ring

/-- Weighted Wiener sum, with each unordered pair counted once,
for a general finite weighted tree metric. -/
theorem tree_weighted_distance (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (r : V) (d : V → ℝ) :
    weightedNumerator d (fun i j ↦ (G.dist i j : ℝ)) =
      ∑ e ∈ G.edgeFinset, massOn d (rootSide G r e)*massOn d (rootSide G r e)ᶜ := by
  let F := fun e ↦ crossIndicator (rootSide G r e)
  have he (i j : V) : (G.dist i j : ℝ)=∑ e ∈ G.edgeFinset, F e i j :=
    tree_distance_cuts G hT r i j
  have hswap : weightSum d d (fun i j ↦ (G.dist i j : ℝ)) =
      ∑ e ∈ G.edgeFinset, weightSum d d (F e) := by
    simp only [weightSum,he,Finset.mul_sum]
    calc
      _ = ∑ i, ∑ e ∈ G.edgeFinset, ∑ j, d i*d j*F e i j :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_comm
  unfold weightedNumerator
  rw [hswap,Finset.sum_div]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [show weightSum d d (F e)=_ from
    cross_weight_sum d (rootSide G r e)]; ring

#print axioms tree_weighted_distance
end
end KiwiLean.S0007
