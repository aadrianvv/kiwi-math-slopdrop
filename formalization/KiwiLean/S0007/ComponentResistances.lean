import KiwiLean.S0007.BridgeResistance
import KiwiLean.S0007.BridgeSeries
import KiwiLean.S0007.NetworkBounds
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! The effective resistances used by the barbell formula really are
the electrical resistances of the two graph types, not abstract inputs.
On a complete graph the value off the diagonal is 2/n. On any tree it
is ordinary graph distance, by deletion of each edge in its unique path. -/
open scoped BigOperators
open Finset KiwiLean.S0001
noncomputable section
namespace KiwiLean.S0007.Electrical
variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev completeNetwork (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] : Network V :=
  ofGraph (⊤ : SimpleGraph V) SimpleGraph.connected_top

lemma complete_L [Nonempty V] (f : V → ℝ) (i : V) :
    Cut.fullL (completeNetwork V).c f i = Fintype.card V*f i-∑ j, f j := by
  calc
    _ = ∑ j, (f i-f j) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : i=j
      · subst j; simp
      · simp [completeNetwork,ofGraph,SimpleGraph.top_adj,hj]
    _ = _ := by simp [Finset.sum_sub_distrib]

/-- Every distinct pair of vertices of a unit complete graph has
effective resistance 2/n, including n=2. -/
theorem complete_resistance [Nonempty V] (s t : V) :
    resistance (completeNetwork V) s t = (if s=t then 0 else 2/(Fintype.card V:ℝ)) := by
  by_cases h : s=t
  · subst t; simp [resistance_self]
  simp only [h,↓reduceIte]
  let n := (Fintype.card V : ℝ)
  let f := fun i ↦ (Cut.cutDelta s i-Cut.cutDelta t i)/n
  have hn : n≠0 := by dsimp [n]; positivity
  have hsum : ∑ j, f j = 0 := by
    simp [f,← Finset.sum_div,Finset.sum_sub_distrib,Cut.cutDelta]
  have hl (i : V) : Cut.fullL (completeNetwork V).c f i=Cut.cutDelta s i-Cut.cutDelta t i := by
    rw [complete_L,hsum,sub_zero]
    change n*((Cut.cutDelta s i-Cut.cutDelta t i)/n)=_
    field_simp [hn]
  rw [resistance_of_unit_solution (completeNetwork V) s t f hl]
  simp [f,Cut.cutDelta,h,Ne.symm h,n]
  ring

/-- All the edges of the unique path in a tree separate its endpoints;
this realizes exactly the metric upper bound on resistance. -/
theorem tree_resistance_eq_dist (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (s t : V) :
    resistance (ofGraph G hT.connected) s t = (G.dist s t : ℝ) := by
  classical
  obtain ⟨p,hp⟩ := hT.connected.preconnected.exists_isPath s t
  let I := Fin p.edges.length
  let a := fun k : I ↦ p.getVert k.val
  let b := fun k : I ↦ p.getVert (k.val+1)
  have he (k : I) : p.edges.get k = s(a k,b k) :=
    SimpleGraph.Walk.getElem_edges (p:=p) k.isLt
  have hd : Function.Injective (fun k : I ↦ s(a k,b k)) := by
    intro k l h
    exact hp.isTrail.edges_nodup.injective_get ((he k).trans (h.trans (he l).symm))
  have hs (k : I) : ¬ (G.deleteEdges {s(a k,b k)}).Reachable s t := by
    intro hr
    obtain ⟨q,hq⟩ := G.reachable_deleteEdges_iff_exists_walk.mp hr
    have hu := (hT.isAcyclic.subsingleton_path s t).elim q.toPath ⟨p,hp⟩
    apply hq
    apply q.edges_toPath_subset_edges
    rw [hu,← he k]
    exact List.get_mem p.edges k
  have h₁ := separated_by_many_edges G hT.connected s t a b hd hs
  have h₂ : (G.dist s t : ℝ) ≤ p.length := by exact_mod_cast G.dist_le p
  apply le_antisymm (resistance_le_graph_distance G hT.connected s t)
  exact h₂.trans (by simpa only [I,Fintype.card_fin,SimpleGraph.Walk.length_edges] using h₁)


private lemma path_walk_value_bound {n : ℕ} {u v : Fin n}
    (p : (SimpleGraph.pathGraph n).Walk u v) : v.val ≤ u.val+p.length := by
  induction p with
  | nil => simp
  | @cons a b c e q ih =>
    have h := SimpleGraph.pathGraph_adj.mp e
    rw [SimpleGraph.Walk.length_cons]
    omega

private lemma path_dist_step_bound (n i : ℕ) (hi : i<n) (k : ℕ) :
    ∀ h : i+k<n, (SimpleGraph.pathGraph n).dist ⟨i,hi⟩ ⟨i+k,h⟩ ≤ k := by
  induction k with
  | zero => intro h; simp
  | succ k ih =>
    intro h
    have hik : i+k<n := by omega
    have hadj : (SimpleGraph.pathGraph n).Adj ⟨i+k,hik⟩ ⟨i+(k+1),h⟩ :=
      SimpleGraph.pathGraph_adj.mpr (.inl (by simp [Nat.add_assoc]))
    have ht := hadj.reachable.dist_triangle_right ⟨i,hi⟩
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at ht
    exact ht.trans (Nat.add_le_add_right (ih hik) 1)

/-- Integer distance along the corridor; no marking or preassigned
resistance metric occurs in the hypotheses. -/
theorem path_dist_of_le (n : ℕ) (i j : Fin (n+1)) (h : i.val ≤ j.val) :
    (SimpleGraph.pathGraph (n+1)).dist i j = j.val-i.val := by
  obtain ⟨p,hp⟩ := (SimpleGraph.connected_pathGraph_add_one n).exists_walk_length_eq_dist i j
  have hlo := path_walk_value_bound p
  let k := j.val-i.val
  have he : i.val+k=j.val := by dsimp [k]; omega
  have hhi := path_dist_step_bound (n+1) i.val i.isLt k (by rw [he]; exact j.isLt)
  have hu : (SimpleGraph.pathGraph (n+1)).dist i j ≤ k := by simpa only [he] using hhi
  dsimp only [k] at hu
  omega

/-- Electrical corridor resistance for all pairs, in the exact absolute
value form used by the barbell polynomial. -/
theorem path_resistance (n : ℕ) (i j : Fin (n+1)) :
    resistance (ofGraph (SimpleGraph.pathGraph (n+1))
      (SimpleGraph.connected_pathGraph_add_one n)) i j = |(i.val:ℝ)-(j.val:ℝ)| := by
  wlog h : i.val ≤ j.val generalizing i j
  · rw [resistance_symm,abs_sub_comm]; exact this j i (by omega)
  rw [tree_resistance_eq_dist _ (SimpleGraph.isTree_pathGraph_add_one n),
    path_dist_of_le n i j h,Nat.cast_sub h,abs_of_nonpos]
  · ring
  · exact sub_nonpos.mpr (by exact_mod_cast h)

#print axioms path_resistance

#print axioms complete_resistance
#print axioms tree_resistance_eq_dist
end KiwiLean.S0007.Electrical
