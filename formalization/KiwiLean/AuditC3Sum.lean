module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Partitioning a connected graph into non-leaf vertices and their attached leaves,
then canceling the two oriented charges of each non-leaf edge. -/

@[expose] public section
namespace KiwiLean.AuditC3

open SimpleGraph Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Original graph vertices of total degree at least two. -/
def coreVertices : Finset V := univ.filter fun v => 2 ≤ G.degree v

/-- Leaves adjacent to the given vertex. -/
def leafNeighbors (v : V) : Finset V := (G.neighborFinset v).filter fun w => G.degree w = 1

/-- Non-leaves adjacent to the given vertex. -/
def coreNeighbors (v : V) : Finset V := (G.neighborFinset v).filter fun w => 2 ≤ G.degree w

@[simp] theorem mem_coreVertices {v : V} : v ∈ coreVertices G ↔ 2 ≤ G.degree v := by
  simp [coreVertices]

@[simp] theorem mem_leafNeighbors {v w : V} :
    w ∈ leafNeighbors G v ↔ G.Adj v w ∧ G.degree w = 1 := by
  simp [leafNeighbors]

@[simp] theorem mem_coreNeighbors {v w : V} :
    w ∈ coreNeighbors G v ↔ G.Adj v w ∧ 2 ≤ G.degree w := by
  simp [coreNeighbors]

theorem card_coreNeighbors_add_leafNeighbors (v : V) :
    (coreNeighbors G v).card+(leafNeighbors G v).card = G.degree v := by
  classical
  have hdis : Disjoint (coreNeighbors G v) (leafNeighbors G v) := by
    refine disjoint_left.mpr fun w hw hw' => ?_
    have h := ((mem_coreNeighbors G).mp hw).2
    have h' := ((mem_leafNeighbors G).mp hw').2
    omega
  have he : coreNeighbors G v ∪ leafNeighbors G v = G.neighborFinset v := by
    ext w
    simp only [mem_union, mem_coreNeighbors, mem_leafNeighbors, mem_neighborFinset]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro h
      have hpos := h.degree_pos_right
      by_cases hi : G.degree w = 1
      · exact Or.inr ⟨h,hi⟩
      · exact Or.inl ⟨h,by omega⟩
  rw [← card_union_of_disjoint hdis, he, card_neighborFinset_eq_degree]


private theorem adj_unique_of_leaf {u v w : V} (hu : G.degree u = 1)
    (hv : G.Adj u v) (hw : G.Adj u w) : w = v := by
  obtain ⟨z, _, hz⟩ := degree_eq_one_iff_existsUnique_adj.mp hu
  exact (hz w hw).trans (hz v hv).symm

private theorem walk_in_adjacent_leaves {u v a b : V} (hu : G.degree u = 1)
    (hv : G.degree v = 1) (huv : G.Adj u v) (p : G.Walk a b)
    (ha : a = u ∨ a = v) : b = u ∨ b = v := by
  induction p with
  | nil => exact ha
  | cons hab _ ih =>
    apply ih
    rcases ha with rfl | rfl
    · exact Or.inr (adj_unique_of_leaf G hu huv hab)
    · exact Or.inl (adj_unique_of_leaf G hv huv.symm hab)

/-- In a connected graph on at least three vertices a leaf's sole neighbor is in the core. -/
theorem core_of_leaf_adj (hG : G.Connected) (hn : 3 ≤ Fintype.card V) {u v : V}
    (hu : G.degree u = 1) (huv : G.Adj u v) : v ∈ coreVertices G := by
  classical
  rw [mem_coreVertices]
  have hpos := huv.degree_pos_right
  by_contra! h
  have hv : G.degree v = 1 := by omega
  have hsub : (univ : Finset V) ⊆ {u,v} := by
    intro x _
    obtain ⟨p⟩ := hG.preconnected u x
    simpa using walk_in_adjacent_leaves G hu hv huv p (Or.inl rfl)
  have hcard := Finset.card_le_card hsub
  rw [card_univ, card_insert_of_notMem (by simpa using huv.ne), card_singleton] at hcard
  omega

/-- Each leaf is attached to exactly one core vertex. -/
theorem exists_unique_parent (hG : G.Connected) (hn : 3 ≤ Fintype.card V) {u : V}
    (hu : G.degree u = 1) :
    ∃! v, v ∈ coreVertices G ∧ u ∈ leafNeighbors G v := by
  obtain ⟨v, hv, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hu
  refine ⟨v, ⟨core_of_leaf_adj G hG hn hu hv, (mem_leafNeighbors G).mpr ⟨hv.symm, hu⟩⟩, ?_⟩
  intro w hw
  exact huniq _ ((mem_leafNeighbors G).mp hw.2).1.symm

private theorem not_mem_own_leafNeighbors (v : V) : v ∉ leafNeighbors G v := by simp

variable [DecidableEq V]

private def groupVertices (v : V) : Finset V := insert v (leafNeighbors G v)

private theorem groups_cover (hG : G.Connected) (hn : 3 ≤ Fintype.card V) :
    (coreVertices G).biUnion (groupVertices G) = univ := by
  apply eq_univ_of_forall
  intro u
  by_cases hu : u ∈ coreVertices G
  · exact mem_biUnion.mpr ⟨u, hu, mem_insert_self ..⟩
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hpos := hG.preconnected.degree_pos_of_nontrivial u
    have hlt := (mem_coreVertices G).not.mp hu
    have hd : G.degree u = 1 := by omega
    obtain ⟨v, ⟨hv, hu'⟩, _⟩ := exists_unique_parent G hG hn hd
    exact mem_biUnion.mpr ⟨v, hv, mem_insert_of_mem hu'⟩

private theorem groups_disjoint :
    (↑(coreVertices G) : Set V).PairwiseDisjoint (groupVertices G) := by
  intro u hu v hv huv
  refine disjoint_left.mpr fun w hw hw' => ?_
  have hu' := (mem_coreVertices G).mp hu
  have hv' := (mem_coreVertices G).mp hv
  rcases mem_insert.mp hw with h | h <;> rcases mem_insert.mp hw' with h' | h'
  · exact huv (h.symm.trans h')
  · have hd := ((mem_leafNeighbors G).mp h').2
    rw [h] at hd
    omega
  · have hd := ((mem_leafNeighbors G).mp h).2
    rw [h'] at hd
    omega
  · have hwu := (mem_leafNeighbors G).mp h
    have hwv := (mem_leafNeighbors G).mp h'
    exact huv (adj_unique_of_leaf G hwu.2 hwv.1.symm hwu.1.symm)

/-- The chargeable group consists of the non-leaf vertex and one unit per attached leaf. -/
def groupSize (v : V) : ℕ := (leafNeighbors G v).card + 1

/-- The contribution of a group when every leaf is selected with probability one half. -/
noncomputable def groupMass (prob : V → ℝ) (v : V) : ℝ :=
  prob v + ((leafNeighbors G v).card:ℝ)/2

theorem sum_groupSize (hG : G.Connected) (hn : 3 ≤ Fintype.card V) :
    ∑ v ∈ coreVertices G, groupSize G v = Fintype.card V := by
  have hc := card_biUnion (groups_disjoint G)
  rw [groups_cover G hG hn, card_univ] at hc
  rw [hc]
  apply sum_congr rfl
  intro v _
  exact (card_insert_of_notMem (not_mem_own_leafNeighbors G v)).symm

theorem sum_groupMass_eq_total (hG : G.Connected) (hn : 3 ≤ Fintype.card V)
    (prob : V → ℝ) (hleaf : ∀ v, G.degree v = 1 → prob v = 1/2) :
    ∑ v ∈ coreVertices G, groupMass G prob v = ∑ v, prob v := by
  have hs := sum_biUnion (f := prob) (groups_disjoint G)
  rw [groups_cover G hG hn] at hs
  rw [hs]
  apply sum_congr rfl
  intro v _
  rw [groupVertices, groupMass, sum_insert (not_mem_own_leafNeighbors G v)]
  have hp : (∑ w ∈ leafNeighbors G v, prob w) = ∑ _w ∈ leafNeighbors G v, (1/2:ℝ) :=
    sum_congr rfl fun _ hw => hleaf _ ((mem_leafNeighbors G).mp hw).2
  rw [hp, sum_const, nsmul_eq_mul]
  ring


omit [DecidableEq V] in
/-- The signed degree-pair charges on edges from a core vertex. -/
noncomputable def edgeCharge (eta : ℕ → ℕ → ℝ) (v : V) : ℝ :=
  ∑ w ∈ coreNeighbors G v, eta (G.degree v) (G.degree w)

omit [DecidableEq V] in
/-- Both orientations of every core edge occur, so their antisymmetric charges cancel. -/
theorem sum_edgeCharge_eq_zero (eta : ℕ → ℕ → ℝ)
    (heta : ∀ a b, eta a b = -eta b a) :
    ∑ v ∈ coreVertices G, edgeCharge G eta v = 0 := by
  let A (v w : V) : ℝ := if G.Adj v w then eta (G.degree v) (G.degree w) else 0
  have hrep (v : V) : edgeCharge G eta v = ∑ w ∈ coreVertices G, A v w := by
    have he : coreNeighbors G v = (coreVertices G).filter (G.Adj v) := by
      ext w
      simp [and_comm]
    rw [edgeCharge, he, sum_filter]
  have hasym (v w : V) : A v w = -A w v := by
    have hsym : G.Adj v w ↔ G.Adj w v := ⟨Adj.symm, Adj.symm⟩
    by_cases h : G.Adj v w
    · simp only [A, ite_eq_left h, ite_eq_left (hsym.mp h), heta (G.degree v) (G.degree w)]
    · simp [A, h, hsym.not.mp h]
  simp_rw [hrep]
  have hflip : ∑ v ∈ coreVertices G, ∑ w ∈ coreVertices G, A v w =
      -(∑ v ∈ coreVertices G, ∑ w ∈ coreVertices G, A v w) := by
    calc
      _ = ∑ v ∈ coreVertices G, ∑ w ∈ coreVertices G, A w v := sum_comm
      _ = ∑ v ∈ coreVertices G, ∑ w ∈ coreVertices G, -A v w := by
        apply sum_congr rfl
        intro v _
        exact sum_congr rfl fun w _ => hasym w v
      _ = _ := by simp only [sum_neg_distrib]
  linarith only [hflip]

/-- The local budget consists of the common per-vertex target plus the oriented charges. -/
noncomputable def localBudget (q : ℝ) (eta : ℕ → ℕ → ℝ) (v : V) : ℝ :=
  q*(groupSize G v:ℝ) + edgeCharge G eta v

private theorem sum_localBudget (hG : G.Connected) (hn : 3 ≤ Fintype.card V) (q : ℝ)
    (eta : ℕ → ℕ → ℝ) (heta : ∀ a b, eta a b = -eta b a) :
    (∑ v ∈ coreVertices G, localBudget G q eta v) = q*(Fintype.card V:ℝ) := by
  simp_rw [localBudget]
  rw [sum_add_distrib, ← mul_sum, sum_edgeCharge_eq_zero G eta heta, add_zero,
    ← Nat.cast_sum, sum_groupSize G hG hn]

/-- Summing the local probability bounds gives the global expectation inequality. -/
theorem sum_probability_le_of_local (hG : G.Connected) (hn : 3 ≤ Fintype.card V)
    (prob : V → ℝ) (q : ℝ) (eta : ℕ → ℕ → ℝ) (heta : ∀ a b, eta a b = -eta b a)
    (hleaf : ∀ v, G.degree v = 1 → prob v = 1/2)
    (hlocal : ∀ v ∈ coreVertices G, groupMass G prob v ≤ localBudget G q eta v) :
    (∑ v, prob v) ≤ q*(Fintype.card V:ℝ) := by
  rw [← sum_groupMass_eq_total G hG hn prob hleaf, ← sum_localBudget G hG hn q eta heta]
  exact sum_le_sum hlocal

/-- Equality in the global sum is equivalent to equality in every core group. -/
theorem sum_probability_eq_iff_local_eq (hG : G.Connected) (hn : 3 ≤ Fintype.card V)
    (prob : V → ℝ) (q : ℝ) (eta : ℕ → ℕ → ℝ) (heta : ∀ a b, eta a b = -eta b a)
    (hleaf : ∀ v, G.degree v = 1 → prob v = 1/2)
    (hlocal : ∀ v ∈ coreVertices G, groupMass G prob v ≤ localBudget G q eta v) :
    (∑ v, prob v) = q*(Fintype.card V:ℝ) ↔
      ∀ v ∈ coreVertices G, groupMass G prob v = localBudget G q eta v := by
  rw [← sum_groupMass_eq_total G hG hn prob hleaf, ← sum_localBudget G hG hn q eta heta]
  exact sum_eq_sum_iff_of_le hlocal

#print axioms exists_unique_parent
#print axioms sum_groupSize
#print axioms sum_groupMass_eq_total
#print axioms sum_edgeCharge_eq_zero
#print axioms sum_probability_le_of_local
#print axioms sum_probability_eq_iff_local_eq

end KiwiLean.AuditC3
