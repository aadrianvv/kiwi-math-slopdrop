module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

/-!
# Graph rigidity for the fixed-size independent-set bound

The graph bridge in R549/RIGIDITY.md is independent of the envelope.
For a positive regular graph, the absence of the singleton and pair
neighborhood witnesses forces each component to be a balanced complete
bipartite graph. We use equality of neighborhoods of vertices sharing
a neighbor, rather than choosing a shortest path.
-/

set_option autoImplicit false

namespace KiwiLean.R549

variable {V : Type*}

/-- A singleton with an edge in its open neighborhood. -/
def TriangleWitness (G : SimpleGraph V) : Prop :=
  ∃ v a b : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b

/-- An edge in the union of the neighborhoods of an ordered independent pair. -/
def NeighborhoodPairWitness (G : SimpleGraph V) : Prop :=
  ∃ u v a b : V, u ≠ v ∧ ¬ G.Adj u v ∧
    (G.Adj u a ∨ G.Adj v a) ∧ (G.Adj u b ∨ G.Adj v b) ∧ G.Adj a b

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A closed complete bipartite block whose two parts both have size `d`.
The equalities of full neighborhood sets exclude edges out of the block. -/
structure BipartiteBlock (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (left right : Finset V) : Prop where
  disjoint : Disjoint left right
  leftCard : left.card = d
  rightCard : right.card = d
  leftNeighbors : ∀ v ∈ left, G.neighborFinset v = right
  rightNeighbors : ∀ v ∈ right, G.neighborFinset v = left

/-- Every vertex belongs to a closed balanced complete bipartite block. -/
def BalancedBipartiteBlocks (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Prop :=
  ∀ v : V, ∃ left right : Finset V, v ∈ left ∧ BipartiteBlock G d left right

namespace BipartiteBlock

variable {d : ℕ} {left right : Finset V}

theorem adj_iff_mem_right (h : BipartiteBlock G d left right) {v w : V} (hv : v ∈ left) : G.Adj v w ↔ w ∈ right := by
  rw [← h.leftNeighbors v hv]
  exact (G.mem_neighborFinset v w).symm

theorem adj_iff_mem_left (h : BipartiteBlock G d left right) {v w : V} (hv : v ∈ right) : G.Adj v w ↔ w ∈ left := by
  rw [← h.rightNeighbors v hv]
  exact (G.mem_neighborFinset v w).symm

/-- The two parts of a block give exactly the vertices in its connected component. -/
theorem reachable_iff_mem_union [DecidableEq V] (h : BipartiteBlock G d left right) (dPositive : 0 < d) {v w : V} (hv : v ∈ left) :
    G.Reachable v w ↔ w ∈ left ∪ right := by
  constructor
  · intro reachable
    have chain := (G.reachable_iff_reflTransGen _ _).mp reachable
    clear reachable
    induction chain with
    | refl => exact Finset.mem_union_left _ hv
    | tail _ lastEdge ih =>
      rcases Finset.mem_union.mp ih with insideLeft | insideRight
      · exact Finset.mem_union_right _ ((h.adj_iff_mem_right insideLeft).mp lastEdge)
      · exact Finset.mem_union_left _ ((h.adj_iff_mem_left insideRight).mp lastEdge)
  · intro inside
    rcases Finset.mem_union.mp inside with insideLeft | insideRight
    · have nonempty : right.Nonempty := Finset.card_pos.mp (by rw [h.rightCard]; exact dPositive)
      obtain ⟨z, hz⟩ := nonempty
      exact (((h.adj_iff_mem_right hv).mpr hz).reachable).trans
        (((h.adj_iff_mem_left hz).mpr insideLeft).reachable)
    · exact ((h.adj_iff_mem_right hv).mpr insideRight).reachable

/-- Each closed balanced block is literally an induced connected component
isomorphic to `K_{d,d}`, not merely a subgraph isomorphic to one. -/
theorem reachableComponentIso (h : BipartiteBlock G d left right)
    (dPositive : 0 < d) {v : V} (hv : v ∈ left) :
    Nonempty (G.induce {w | G.Reachable v w} ≃g completeBipartiteGraph (Fin d) (Fin d)) := by
  classical
  let C := {w : V // G.Reachable v w}
  let toComponent : (↑left ⊕ ↑right) → C
    | .inl a => ⟨a, (h.reachable_iff_mem_union dPositive hv).mpr (Finset.mem_union_left _ a.property)⟩
    | .inr b => ⟨b, (h.reachable_iff_mem_union dPositive hv).mpr (Finset.mem_union_right _ b.property)⟩
  have injective : Function.Injective toComponent := by
    rintro (a | a) (b | b) same
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : C => z.val) same))
    · have vertexSame : a.val = b.val := congrArg (fun z : C => z.val) same
      exact False.elim ((Finset.disjoint_left.mp h.disjoint) a.property
        (by simpa only [vertexSame] using b.property))
    · have vertexSame : a.val = b.val := congrArg (fun z : C => z.val) same
      exact False.elim ((Finset.disjoint_left.mp h.disjoint) b.property
        (by simpa only [vertexSame] using a.property))
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun z : C => z.val) same))
  have onto : Function.Surjective toComponent := by
    intro x
    rcases Finset.mem_union.mp ((h.reachable_iff_mem_union dPositive hv).mp x.property) with
      inLeft | inRight
    · exact ⟨Sum.inl ⟨x, inLeft⟩, Subtype.ext rfl⟩
    · exact ⟨Sum.inr ⟨x, inRight⟩, Subtype.ext rfl⟩
  have bijective : Function.Bijective toComponent := ⟨injective, onto⟩
  let e : (↑left ⊕ ↑right) ≃ C := Equiv.ofBijective toComponent bijective
  have eApplies (x : ↑left ⊕ ↑right) : e x = toComponent x :=
    Equiv.ofBijective_apply toComponent bijective x
  have leftValue (a : ↑left) : (e (Sum.inl a)).val = a.val :=
    congrArg (fun z : C => z.val) (eApplies (Sum.inl a))
  have rightValue (b : ↑right) : (e (Sum.inr b)).val = b.val :=
    congrArg (fun z : C => z.val) (eApplies (Sum.inr b))
  let fromParts : completeBipartiteGraph (↑left) (↑right) ≃g G.induce {w | G.Reachable v w} :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        change G.Adj (e a).val (e b).val ↔ (completeBipartiteGraph (↑left) (↑right)).Adj a b
        rcases a with a | a <;> rcases b with b | b
        · rw [leftValue, leftValue]
          have notAdj : ¬ G.Adj a.val b.val := fun edge =>
            (Finset.disjoint_left.mp h.disjoint) b.property ((h.adj_iff_mem_right a.property).mp edge)
          simpa [completeBipartiteGraph_adj] using notAdj
        · rw [leftValue, rightValue]
          have edge : G.Adj a.val b.val := (h.adj_iff_mem_right a.property).mpr b.property
          simpa [completeBipartiteGraph_adj] using edge
        · rw [rightValue, leftValue]
          have edge : G.Adj a.val b.val := (h.adj_iff_mem_left a.property).mpr b.property
          simpa [completeBipartiteGraph_adj] using edge
        · rw [rightValue, rightValue]
          have notAdj : ¬ G.Adj a.val b.val := fun edge =>
            (Finset.disjoint_left.mp h.disjoint) ((h.adj_iff_mem_left a.property).mp edge) b.property
          simpa [completeBipartiteGraph_adj] using notAdj }
  let leftToFin : (↑left) ≃ Fin d := Fintype.equivFinOfCardEq (by simpa using h.leftCard)
  let rightToFin : (↑right) ≃ Fin d := Fintype.equivFinOfCardEq (by simpa using h.rightCard)
  exact ⟨fromParts.symm.trans (SimpleGraph.completeBipartiteGraphCongr leftToFin rightToFin)⟩

end BipartiteBlock

omit [Fintype V] [DecidableRel G.Adj] in
/-- A mismatch between neighborhoods of vertices sharing a neighbor would
produce either a triangle or an edge in the neighborhood of an independent pair. -/
private theorem adj_transfer_of_common_neighbor (noTriangle : ¬ TriangleWitness G)
    (noPair : ¬ NeighborhoodPairWitness G) {v u w x : V}
    (vu : G.Adj v u) (vw : G.Adj v w) (ux : G.Adj u x) : G.Adj w x := by
  classical
  by_contra wx
  have distinct : w ≠ x := by
    intro same
    subst x
    exact noTriangle ⟨v, u, w, vu, vw, ux⟩
  exact noPair ⟨w, x, v, u, distinct, wx, Or.inl vw.symm, Or.inr ux.symm, vu⟩

private theorem neighborFinset_eq_of_shared_neighbor (noTriangle : ¬ TriangleWitness G)
    (noPair : ¬ NeighborhoodPairWitness G) {v u w : V}
    (vu : G.Adj v u) (vw : G.Adj v w) : G.neighborFinset u = G.neighborFinset w := by
  ext x
  simp only [SimpleGraph.mem_neighborFinset]
  constructor
  · exact adj_transfer_of_common_neighbor noTriangle noPair vu vw
  · exact adj_transfer_of_common_neighbor noTriangle noPair vw vu

/-- The nonextremal graph must have one of the local witnesses detected by the
strictness estimates. This direction needs no coefficient inequality. -/
theorem balancedBlocks_of_noWitnesses {d : ℕ} (dPositive : 0 < d)
    (regular : G.IsRegularOfDegree d) (noTriangle : ¬ TriangleWitness G)
    (noPair : ¬ NeighborhoodPairWitness G) : BalancedBipartiteBlocks G d := by
  intro v
  obtain ⟨w, vw⟩ := (G.degree_pos_iff_exists_adj v).mp
    (by simpa only [regular.degree_eq v] using dPositive)
  refine ⟨G.neighborFinset w, G.neighborFinset v, (G.mem_neighborFinset w v).mpr vw.symm, ?_⟩
  constructor
  · apply Finset.disjoint_left.mpr
    intro a aw av
    exact noTriangle ⟨v, w, a, vw, (G.mem_neighborFinset v a).mp av,
      (G.mem_neighborFinset w a).mp aw⟩
  · simpa only [SimpleGraph.card_neighborFinset_eq_degree] using regular.degree_eq w
  · simpa only [SimpleGraph.card_neighborFinset_eq_degree] using regular.degree_eq v
  · intro a ha
    exact neighborFinset_eq_of_shared_neighbor noTriangle noPair
      ((G.mem_neighborFinset w a).mp ha) vw.symm
  · intro b hb
    exact neighborFinset_eq_of_shared_neighbor noTriangle noPair
      ((G.mem_neighborFinset v b).mp hb) vw

theorem noTriangle_of_balancedBlocks {d : ℕ} (blocks : BalancedBipartiteBlocks G d) :
    ¬ TriangleWitness G := by
  rintro ⟨v, a, b, va, vb, ab⟩
  obtain ⟨left, right, hv, block⟩ := blocks v
  have ha := (block.adj_iff_mem_right hv).mp va
  have bRight := (block.adj_iff_mem_right hv).mp vb
  have bLeft := (block.adj_iff_mem_left ha).mp ab
  exact (Finset.disjoint_left.mp block.disjoint) bLeft bRight

private theorem crossNeighborhoodEdge_forces_adj {d : ℕ} (blocks : BalancedBipartiteBlocks G d)
    {u v a b : V} (ua : G.Adj u a) (vb : G.Adj v b) (ab : G.Adj a b) : G.Adj u v := by
  obtain ⟨left, right, hu, block⟩ := blocks u
  have ha := (block.adj_iff_mem_right hu).mp ua
  have hb := (block.adj_iff_mem_left ha).mp ab
  exact (block.adj_iff_mem_right hu).mpr ((block.adj_iff_mem_right hb).mp vb.symm)

theorem noNeighborhoodPair_of_balancedBlocks {d : ℕ}
    (blocks : BalancedBipartiteBlocks G d) : ¬ NeighborhoodPairWitness G := by
  rintro ⟨u, v, a, b, _, uv, ha, hb, ab⟩
  have noTriangle := noTriangle_of_balancedBlocks blocks
  rcases ha with ua | va <;> rcases hb with ub | vb
  · exact noTriangle ⟨u, a, b, ua, ub, ab⟩
  · exact uv (crossNeighborhoodEdge_forces_adj blocks ua vb ab)
  · exact uv (crossNeighborhoodEdge_forces_adj blocks ub va ab.symm)
  · exact noTriangle ⟨v, a, b, va, vb, ab⟩

/-- Recover the canonical balanced complete bipartite graph on every component. -/
theorem everyComponentIso_of_balancedBlocks {d : ℕ}
    (dPositive : 0 < d) (blocks : BalancedBipartiteBlocks G d) (v : V) :
    Nonempty (G.induce {w | G.Reachable v w} ≃g completeBipartiteGraph (Fin d) (Fin d)) := by
  obtain ⟨left, right, hv, block⟩ := blocks v
  exact block.reachableComponentIso dPositive hv

theorem balancedBlocks_iff_noWitnesses {d : ℕ} (dPositive : 0 < d)
    (regular : G.IsRegularOfDegree d) :
    BalancedBipartiteBlocks G d ↔ (¬ TriangleWitness G ∧ ¬ NeighborhoodPairWitness G) :=
  ⟨fun blocks => ⟨noTriangle_of_balancedBlocks blocks, noNeighborhoodPair_of_balancedBlocks blocks⟩,
    fun ⟨noTriangle, noPair⟩ => balancedBlocks_of_noWitnesses dPositive regular noTriangle noPair⟩

/-- At `|V| = 2d`, a triangle-free regular graph is already a closed
complete bipartite block: each neighbor must use every vertex on the other side. -/
theorem balancedBlocks_of_triangleFree_card_twice_degree {d : ℕ}
    (regular : G.IsRegularOfDegree d) (order : Fintype.card V = 2 * d)
    (noTriangle : ¬ TriangleWitness G) : BalancedBipartiteBlocks G d := by
  classical
  intro v
  let right := G.neighborFinset v
  let left := rightᶜ
  have hv : v ∈ left :=
    Finset.mem_compl.mpr (G.notMem_neighborFinset_self v)
  have rightCard : right.card = d := by
    simpa only [right, SimpleGraph.card_neighborFinset_eq_degree] using regular.degree_eq v
  have leftCard : left.card = d := by
    rw [show left = rightᶜ from rfl, Finset.card_compl, order, rightCard]
    omega
  have fromRight (b : V) (hb : b ∈ right) : G.neighborFinset b = left := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ba
      apply Finset.mem_compl.mpr
      intro ha
      exact noTriangle ⟨v, b, a, (G.mem_neighborFinset v b).mp hb,
        (G.mem_neighborFinset v a).mp ha, (G.mem_neighborFinset b a).mp ba⟩
    · simp [regular.degree_eq, leftCard]
  refine ⟨left, right, hv, ⟨?_, leftCard, rightCard, ?_, fromRight⟩⟩
  · apply Finset.disjoint_left.mpr
    intro a ha hb
    exact (Finset.mem_compl.mp ha) hb
  · intro a ha
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro b hb
      have ba : G.Adj b a := (G.mem_neighborFinset b a).mp ((fromRight b hb).symm ▸ ha)
      exact (G.mem_neighborFinset a b).mpr ba.symm
    · simp [regular.degree_eq, rightCard]

/-- A 1-regular graph is a disjoint union of edges, the blocks `K_{1,1}`. -/
theorem balancedBlocks_of_degree_one (regular : G.IsRegularOfDegree 1) :
    BalancedBipartiteBlocks G 1 := by
  intro v
  obtain ⟨w, vw⟩ := (G.degree_pos_iff_exists_adj v).mp (by simp [regular.degree_eq v])
  have neighborIsSingleton {a b : V} (edge : G.Adj a b) : G.neighborFinset a = {b} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset a b).mpr edge)
    · simp [regular.degree_eq a]
  refine ⟨{v}, {w}, by simp, ⟨by simpa using vw.ne, by simp, by simp, ?_, ?_⟩⟩
  · intro a ha
    rw [Finset.mem_singleton.mp ha]
    exact neighborIsSingleton vw
  · intro b hb
    rw [Finset.mem_singleton.mp hb]
    exact neighborIsSingleton vw.symm

/-- The only small-size exceptions to the analytic strictness range. -/
theorem rigiditySmallRange {d M t : ℕ} (dPositive : 0 < d) (divisible : d ∣ M)
    (atLeastFour : 4 ≤ t) (within : t ≤ M) (small : M < d + 3) :
    d = 1 ∨ M = d ∨ (d = 2 ∧ M = 4 ∧ t = 4) := by
  obtain ⟨c, hc⟩ := divisible
  by_cases degreeOne : d = 1
  · exact Or.inl degreeOne
  · by_cases oneBlock : c = 1
    · exact Or.inr (Or.inl (by simpa [oneBlock] using hc))
    · have cNonzero : c ≠ 0 := by
        intro cZero
        simp [cZero] at hc
        omega
      have cGeTwo : 2 ≤ c := by omega
      have twiceDegree : 2 * d ≤ M := by rw [hc, mul_comm 2 d]; exact Nat.mul_le_mul_left d cGeTwo
      exact Or.inr (Or.inr (by omega))

#print axioms balancedBlocks_iff_noWitnesses
#print axioms balancedBlocks_of_triangleFree_card_twice_degree
#print axioms BipartiteBlock.reachable_iff_mem_union
#print axioms everyComponentIso_of_balancedBlocks
#print axioms rigiditySmallRange

end KiwiLean.R549
