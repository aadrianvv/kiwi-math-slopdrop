import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Kahn's fixed-size bound: graph counting in the residual state

Here we prove the two counting identities in (1) of R549's `PROOF.md`.
The coefficientwise envelope is deliberately separate from these finite graph facts.
-/

open scoped BigOperators
open Finset

namespace KiwiLean.R549

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every vertex adjacent to at least one member of the exposed set. -/
def boundary (S : Finset V) : Finset V :=
  univ.filter (fun v => ∃ s ∈ S, G.Adj s v)

/-- The vertices still available after exposing `S`. -/
def residual (S : Finset V) : Finset V :=
  univ \ (S ∪ boundary G S)

/-- Valid additional sets of a specified size. -/
def independentExtensions (S : Finset V) (t : ℕ) : Finset (Finset V) :=
  ((residual G S).powersetCard t).filter (fun T => G.IsIndepSet (T : Set V))

/-- The coefficient of degree `t` in the independence polynomial of the residual graph. -/
def extensionCount (S : Finset V) (t : ℕ) : ℕ :=
  (independentExtensions G S t).card

/-- Count the neighbors of `v` that belong to `A`. -/
def degreeIn (A : Finset V) (v : V) : ℕ :=
  (A.filter (G.Adj v)).card

/-- The degree of `v` among the available vertices. -/
def residualDegree (S : Finset V) (v : V) : ℕ :=
  degreeIn G (residual G S) v

omit [DecidableEq V] in
@[simp] theorem mem_boundary {S : Finset V} {v : V} :
    v ∈ boundary G S ↔ ∃ s ∈ S, G.Adj s v := by
  simp [boundary]

theorem mem_residual {S : Finset V} {v : V} :
    v ∈ residual G S ↔ v ∉ S ∧ ∀ s ∈ S, ¬ G.Adj s v := by
  simp [residual, not_or]

theorem mem_independentExtensions {S T : Finset V} {t : ℕ} :
    T ∈ independentExtensions G S t ↔
      T ⊆ residual G S ∧ T.card = t ∧ G.IsIndepSet (T : Set V) := by
  simp [independentExtensions, and_assoc]

omit [DecidableEq V] in
@[simp] theorem boundary_empty : boundary G ∅ = ∅ := by
  ext v
  simp

@[simp] theorem residual_empty : residual G ∅ = univ := by
  simp [residual]

@[simp] theorem extensionCount_zero (S : Finset V) : extensionCount G S 0 = 1 := by
  have emptyOnly : independentExtensions G S 0 = {∅} := by
    ext T
    rw [mem_independentExtensions, Finset.mem_singleton]
    constructor
    · exact fun h => Finset.card_eq_zero.1 h.2.1
    · rintro rfl
      exact ⟨Finset.empty_subset _, rfl, by simp [SimpleGraph.isIndepSet_iff]⟩
  simp [extensionCount, emptyOnly]

theorem mem_residual_insert {S : Finset V} {v w : V} :
    w ∈ residual G (insert v S) ↔
      w ∈ residual G S ∧ w ≠ v ∧ ¬ G.Adj v w := by
  simp only [mem_residual]
  rw [Finset.forall_mem_insert]
  simp only [Finset.mem_insert, not_or]
  tauto

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem independent_iff_noAdj {S : Finset V} :
    G.IsIndepSet (S : Set V) ↔ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := by
  constructor
  · intro independent u hu v hv adjacent
    exact independent hu hv (G.ne_of_adj adjacent) adjacent
  · intro noAdj u hu v hv _
    exact noAdj u hu v hv

theorem independent_insert_of_mem_residual {S : Finset V} {v : V}
    (independent : G.IsIndepSet (S : Set V)) (available : v ∈ residual G S) :
    G.IsIndepSet ((insert v S : Finset V) : Set V) := by
  rw [independent_iff_noAdj] at independent ⊢
  have noAdj := ((mem_residual G).1 available).2
  intro u hu w hw
  rcases Finset.mem_insert.1 hu with huEq | huOld
  · subst u
    rcases Finset.mem_insert.1 hw with hwEq | hwOld
    · subst w
      exact G.irrefl
    · exact fun adjacent => noAdj w hwOld (G.adj_symm adjacent)
  · rcases Finset.mem_insert.1 hw with hwEq | hwOld
    · subst w
      exact noAdj u huOld
    · exact independent u huOld w hwOld

private theorem eraseMarked {S T : Finset V} {t : ℕ} {v : V}
    (setChoice : T ∈ independentExtensions G S (t + 1)) (marked : v ∈ T) :
    T.erase v ∈ independentExtensions G (insert v S) t := by
  obtain ⟨available, size, independent⟩ := (mem_independentExtensions G).1 setChoice
  refine (mem_independentExtensions G).2 ⟨?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨hne, wInT⟩ := Finset.mem_erase.1 hw
    exact (mem_residual_insert G).2
      ⟨available wInT, hne, (independent_iff_noAdj G).1 independent v marked w wInT⟩
  · have := Finset.card_erase_add_one marked
    omega
  · rw [independent_iff_noAdj] at independent ⊢
    intro u hu w hw
    exact independent u (Finset.mem_of_mem_erase hu) w (Finset.mem_of_mem_erase hw)

private theorem insertMarked {S T : Finset V} {t : ℕ} {v : V}
    (available : v ∈ residual G S) (childChoice : T ∈ independentExtensions G (insert v S) t) :
    insert v T ∈ independentExtensions G S (t + 1) := by
  obtain ⟨childSubset, size, independent⟩ := (mem_independentExtensions G).1 childChoice
  have subs : ∀ w ∈ T, w ∈ residual G S ∧ w ≠ v ∧ ¬ G.Adj v w :=
    fun w hw => (mem_residual_insert G).1 (childSubset hw)
  have notChosen : v ∉ T := fun hv => (subs v hv).2.1 rfl
  refine (mem_independentExtensions G).2
    ⟨?_, by rw [Finset.card_insert_of_notMem notChosen, size], ?_⟩
  · intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact available
    · exact (subs w hw).1
  · apply independent_insert_of_mem_residual G independent
    exact (mem_residual G).2 ⟨notChosen, fun w hw adj => (subs w hw).2.2 (G.adj_symm adj)⟩

/-- Marking one vertex of an additional `(t+1)`-set counts each such set
`t+1` times. Erasing that mark leaves a `t`-set valid in its child state. -/
theorem marked_extension_count (S : Finset V) (t : ℕ) :
    (t + 1) * extensionCount G S (t + 1) =
      ∑ v ∈ residual G S, extensionCount G (insert v S) t := by
  let parents := (independentExtensions G S (t + 1)).sigma (fun T => T)
  let children := (residual G S).sigma (fun v => independentExtensions G (insert v S) t)
  have parentSize : parents.card = (t + 1) * extensionCount G S (t + 1) := by
    rw [Finset.card_sigma]
    calc
      ∑ T ∈ independentExtensions G S (t + 1), T.card =
          ∑ _T ∈ independentExtensions G S (t + 1), (t + 1) := by
            exact Finset.sum_congr rfl fun T hT => ((mem_independentExtensions G).1 hT).2.1
      _ = _ := by simp [extensionCount, Nat.mul_comm]
  have childSize : children.card = ∑ v ∈ residual G S, extensionCount G (insert v S) t :=
    Finset.card_sigma _ _
  rw [← parentSize, ← childSize]
  refine Finset.card_nbij' (fun p => ⟨p.2, p.1.erase p.2⟩) (fun q => ⟨insert q.1 q.2, q.1⟩)
    ?_ ?_ ?_ ?_
  · rintro ⟨T, v⟩ h
    obtain ⟨hT, hv⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 h)
    exact Finset.mem_coe.2 <| Finset.mem_sigma.2
      ⟨((mem_independentExtensions G).1 hT).1 hv, eraseMarked G hT hv⟩
  · rintro ⟨v, T⟩ h
    obtain ⟨hv, hT⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 h)
    exact Finset.mem_coe.2 <| Finset.mem_sigma.2 ⟨insertMarked G hv hT, Finset.mem_insert_self _ _⟩
  · rintro ⟨T, v⟩ h
    have hv := (Finset.mem_sigma.1 (Finset.mem_coe.1 h)).2
    change (⟨insert v (T.erase v), v⟩ : (Σ _ : Finset V, V)) = ⟨T, v⟩
    rw [Finset.insert_erase hv]
  · rintro ⟨v, T⟩ h
    have hT := (Finset.mem_sigma.1 (Finset.mem_coe.1 h)).2
    have notChosen : v ∉ T := fun hv =>
      ((mem_residual_insert G).1 (((mem_independentExtensions G).1 hT).1 hv)).2.1 rfl
    change (⟨v, (insert v T).erase v⟩ : (Σ _ : V, Finset V)) = ⟨v, T⟩
    rw [Finset.erase_insert notChosen]

/-- Number of independent `t`-sets in the original graph. -/
def independentSetCount (t : ℕ) : ℕ :=
  extensionCount G ∅ t

theorem independentSetCount_eq_card_indepSetFinset (t : ℕ) :
    independentSetCount G t = (G.indepSetFinset t).card := by
  unfold independentSetCount extensionCount
  congr 1
  ext T
  simp [mem_independentExtensions, SimpleGraph.isNIndepSet_iff, and_comm]

theorem extensionCount_le_choose (S : Finset V) (t : ℕ) :
    extensionCount G S t ≤ (residual G S).card.choose t := by
  calc
    extensionCount G S t ≤ ((residual G S).powersetCard t).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = _ := Finset.card_powersetCard _ _

@[simp] theorem extensionCount_one (S : Finset V) :
    extensionCount G S 1 = (residual G S).card := by
  simpa using marked_extension_count G S 0

/-- Exposing one more available vertex removes it and exactly its residual neighbors. -/
theorem residual_card_insert_add (S : Finset V) {v : V} (hv : v ∈ residual G S) :
    (residual G (insert v S)).card + 1 + residualDegree G S v = (residual G S).card := by
  let nonNeighbors := (residual G S).filter (fun w => ¬ G.Adj v w)
  have reduced : residual G (insert v S) = nonNeighbors.erase v := by
    ext w
    simp only [mem_residual_insert G, Finset.mem_erase, nonNeighbors, Finset.mem_filter]
    tauto
  have vRetained : v ∈ nonNeighbors := Finset.mem_filter.2 ⟨hv, G.irrefl⟩
  have eraseCount := Finset.card_erase_add_one vRetained
  have partition := Finset.card_filter_add_card_filter_not (s := residual G S) (G.Adj v)
  change residualDegree G S v + nonNeighbors.card = (residual G S).card at partition
  rw [reduced, eraseCount]
  exact (Nat.add_comm _ _).trans partition

section DegreeCounting

/-- Count ordered adjacent pairs with source in `A` and target in `B`.
If the sets are disjoint this is the number of edges between them. -/
def crossCount (A B : Finset V) : ℕ :=
  ∑ v ∈ A, degreeIn G B v

/-- Count unordered edges of the graph induced on `A`. -/
def internalEdgeCount (A : Finset V) : ℕ :=
  (G.induce (A : Set V)).edgeFinset.card

omit [Fintype V] [DecidableEq V] in
theorem degreeIn_mono {A B : Finset V} (h : A ⊆ B) (v : V) :
    degreeIn G A v ≤ degreeIn G B v := by
  apply Finset.card_le_card
  intro w hw
  obtain ⟨hA, hAdj⟩ := Finset.mem_filter.1 hw
  exact Finset.mem_filter.2 ⟨h hA, hAdj⟩

omit [DecidableEq V] in
theorem degreeIn_univ (v : V) : degreeIn G univ v = G.degree v := by
  rw [degreeIn, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp

omit [Fintype V] [DecidableEq V] in
/-- Reversing the orientation of a cross edge transposes the two degree sums. -/
theorem crossCount_comm (A B : Finset V) : crossCount G A B = crossCount G B A := by
  simp only [crossCount, degreeIn, Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ =>
    Finset.sum_congr rfl fun v _ => if_congr (G.adj_comm v w) rfl rfl

omit [Fintype V] in
private theorem degreeIn_union {B C : Finset V} (disjoint : Disjoint B C) (v : V) :
    degreeIn G (B ∪ C) v = degreeIn G B v + degreeIn G C v := by
  unfold degreeIn
  rw [Finset.filter_union]
  apply Finset.card_union_of_disjoint
  exact disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

omit [Fintype V] in
private theorem crossCount_union_right (A : Finset V) {B C : Finset V}
    (disjoint : Disjoint B C) :
    crossCount G A (B ∪ C) = crossCount G A B + crossCount G A C := by
  unfold crossCount
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => degreeIn_union G disjoint v

omit [Fintype V] [DecidableEq V] in
private theorem crossCount_zero_of_noAdj {A B : Finset V}
    (noAdj : ∀ v ∈ A, ∀ w ∈ B, ¬ G.Adj v w) : crossCount G A B = 0 := by
  apply Finset.sum_eq_zero
  intro v hv
  apply Finset.card_eq_zero.2
  ext w
  simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
  exact fun hw => noAdj v hv w hw.1 hw.2

omit [Fintype V] [DecidableEq V] in
private theorem degreeIn_induced (A : Finset V) (v : (A : Set V)) :
    degreeIn G A v = (G.induce (A : Set V)).degree v := by
  let equivalence : (G.induce (A : Set V)).neighborSet v ≃ ↥(A.filter (G.Adj (v : V))) :=
    { toFun := fun w => ⟨w.1.1, Finset.mem_filter.2 ⟨w.1.2, w.2⟩⟩
      invFun := fun w => ⟨⟨w.1, (Finset.mem_filter.1 w.2).1⟩, (Finset.mem_filter.1 w.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [degreeIn, ← SimpleGraph.card_neighborSet_eq_degree]
  exact (Fintype.card_coe _).symm.trans (Fintype.card_congr equivalence).symm

omit [Fintype V] [DecidableEq V] in
/-- Within one set, each unoriented edge contributes at each endpoint. -/
theorem crossCount_self (A : Finset V) :
    crossCount G A A = 2 * internalEdgeCount G A := by
  unfold crossCount internalEdgeCount
  rw [Finset.sum_subtype A (fun _ => Iff.rfl), ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  exact Finset.sum_congr rfl fun v _ => degreeIn_induced G A v

omit [DecidableEq V] in
theorem boundary_disjoint (S : Finset V) (independent : G.IsIndepSet (S : Set V)) :
    Disjoint S (boundary G S) := by
  apply Finset.disjoint_left.2
  intro v hv hvN
  obtain ⟨u, hu, adjacent⟩ := (mem_boundary G).1 hvN
  exact (independent_iff_noAdj G).1 independent u hu v hv adjacent

private theorem residual_disjoint (S : Finset V) :
    Disjoint (S ∪ boundary G S) (residual G S) := by
  apply Finset.disjoint_left.2
  intro v hv hw
  exact (Finset.mem_sdiff.1 hw).2 hv

private theorem partition_cover (S : Finset V) :
    (S ∪ boundary G S) ∪ residual G S = univ :=
  Finset.union_sdiff_of_subset (Finset.subset_univ _)

theorem card_partition (S : Finset V) (independent : G.IsIndepSet (S : Set V)) :
    S.card + (boundary G S).card + (residual G S).card = Fintype.card V := by
  have count := congrArg Finset.card (partition_cover G S)
  rwa [Finset.card_union_of_disjoint (residual_disjoint G S),
    Finset.card_union_of_disjoint (boundary_disjoint G S independent), Finset.card_univ] at count

private theorem crossCount_partition (S A : Finset V)
    (independent : G.IsIndepSet (S : Set V)) :
    crossCount G A univ =
      crossCount G A S + crossCount G A (boundary G S) + crossCount G A (residual G S) := by
  calc
    crossCount G A univ = crossCount G A ((S ∪ boundary G S) ∪ residual G S) :=
      congrArg (crossCount G A) (partition_cover G S).symm
    _ = _ := by
      rw [crossCount_union_right G A (residual_disjoint G S),
        crossCount_union_right G A (boundary_disjoint G S independent)]

omit [DecidableEq V] in
private theorem crossCount_univ (A : Finset V) {d : ℕ}
    (regular : G.IsRegularOfDegree d) :
    crossCount G A univ = d * A.card := by
  unfold crossCount
  rw [Nat.mul_comm]
  exact Finset.sum_const_nat fun v _ => (degreeIn_univ G v).trans (regular.degree_eq v)

omit [DecidableEq V] in
theorem crossCount_exposed_to_boundary (S : Finset V) {d : ℕ}
    (regular : G.IsRegularOfDegree d) :
    crossCount G S (boundary G S) = d * S.card := by
  rw [← crossCount_univ G S regular]
  apply Finset.sum_congr rfl
  intro v hv
  unfold degreeIn
  congr 1
  ext w
  simp only [Finset.mem_filter, mem_boundary, Finset.mem_univ, true_and]
  exact ⟨And.right, fun adjacent => ⟨⟨v, hv, adjacent⟩, adjacent⟩⟩

/-- All adjacencies from the exposed set land in its boundary, not the residual set. -/
theorem crossCount_residual_to_exposed (S : Finset V) :
    crossCount G (residual G S) S = 0 := by
  apply crossCount_zero_of_noAdj G
  intro v hv w hw adj
  exact ((mem_residual G).1 hv).2 w hw (G.adj_symm adj)

/-- The boundary receives `d * |S|` incidences from `S` and twice its
internal edge count. The remaining incidences are the cross edges to the residual. -/
theorem boundary_degree_budget (S : Finset V) {d : ℕ}
    (regular : G.IsRegularOfDegree d) (independent : G.IsIndepSet (S : Set V)) :
    d * (boundary G S).card =
      d * S.card + 2 * internalEdgeCount G (boundary G S) +
        crossCount G (boundary G S) (residual G S) := by
  have count := crossCount_partition G S (boundary G S) independent
  rwa [crossCount_univ G _ regular, crossCount_comm G (boundary G S) S,
    crossCount_exposed_to_boundary G S regular, crossCount_self G] at count

/-- The residual degree sum and the cross edges are all residual incidences. -/
theorem residual_degree_budget (S : Finset V) {d : ℕ}
    (regular : G.IsRegularOfDegree d) (independent : G.IsIndepSet (S : Set V)) :
    d * (residual G S).card =
      (∑ v ∈ residual G S, residualDegree G S v) +
        crossCount G (boundary G S) (residual G S) := by
  have count := crossCount_partition G S (residual G S) independent
  rw [crossCount_univ G _ regular, crossCount_residual_to_exposed G, zero_add,
    crossCount_comm G (residual G S) (boundary G S)] at count
  exact count.trans (Nat.add_comm _ _)

/-- The degree identity before introducing half-order coordinates. The equality is
over integers because the surplus can be negative even though all degrees are natural. -/
theorem residual_degree_ledger (S : Finset V) {d : ℕ}
    (regular : G.IsRegularOfDegree d) (independent : G.IsIndepSet (S : Set V)) :
    (↑(∑ v ∈ residual G S, residualDegree G S v) : ℤ) =
      (d : ℤ) * ((Fintype.card V : ℤ) - 2 * (boundary G S).card) +
        2 * internalEdgeCount G (boundary G S) := by
  have boundaryIncidences := boundary_degree_budget G S regular independent
  have residualIncidences := residual_degree_budget G S regular independent
  have incidencesWithoutCrossEdges :
      (∑ v ∈ residual G S, residualDegree G S v) + d * (boundary G S).card =
        d * (residual G S).card + d * S.card + 2 * internalEdgeCount G (boundary G S) := by
    omega
  have castIncidences :
      (↑(∑ v ∈ residual G S, residualDegree G S v) : ℤ) + (d : ℤ) * (boundary G S).card =
        (d : ℤ) * (residual G S).card + (d : ℤ) * S.card +
          2 * internalEdgeCount G (boundary G S) := by
    exact_mod_cast incidencesWithoutCrossEdges
  have castPartition :
      (S.card : ℤ) + (boundary G S).card + (residual G S).card = Fintype.card V := by
    exact_mod_cast card_partition G S independent
  calc
    (↑(∑ v ∈ residual G S, residualDegree G S v) : ℤ) =
        (d : ℤ) * ((residual G S).card + S.card - (boundary G S).card) +
          2 * internalEdgeCount G (boundary G S) := by
            linear_combination castIncidences
    _ = _ := by
      congr 2
      omega

/-- The number of remaining slots `m = n/2 - |S|`. -/
def slots (S : Finset V) : ℤ :=
  (↑(Fintype.card V / 2 : ℕ) : ℤ) - S.card

/-- The signed surplus `x = |R| - m`. -/
def surplus (S : Finset V) : ℤ :=
  (residual G S).card - slots S

omit [DecidableEq V] in
theorem double_half_order (evenOrder : 2 ∣ Fintype.card V) :
    (Fintype.card V : ℤ) = 2 * (↑(Fintype.card V / 2 : ℕ) : ℤ) := by
  have orderEven := Nat.mod_eq_zero_of_dvd evenOrder
  exact_mod_cast (show Fintype.card V = 2 * (Fintype.card V / 2) by omega)

/-- The second identity in R549 (1): the residual degree sum equals
`2 d x` plus twice the number of edges internal to the boundary. -/
theorem residual_degree_identity (S : Finset V) {d : ℕ}
    (regular : G.IsRegularOfDegree d) (independent : G.IsIndepSet (S : Set V))
    (evenOrder : 2 ∣ Fintype.card V) :
    (↑(∑ v ∈ residual G S, residualDegree G S v) : ℤ) =
      2 * (d : ℤ) * surplus G S + 2 * internalEdgeCount G (boundary G S) := by
  have doubleHalf := double_half_order evenOrder
  have castPartition :
      (S.card : ℤ) + (boundary G S).card + (residual G S).card = Fintype.card V := by
    exact_mod_cast card_partition G S independent
  have twiceSurplus : (Fintype.card V : ℤ) - 2 * (boundary G S).card = 2 * surplus G S := by
    unfold surplus slots
    omega
  rw [residual_degree_ledger G S regular independent, twiceSurplus]
  ring

theorem twice_surplus_le_residual_degree (S : Finset V) {d : ℕ}
    (regular : G.IsRegularOfDegree d) (independent : G.IsIndepSet (S : Set V))
    (evenOrder : 2 ∣ Fintype.card V) :
    2 * (d : ℤ) * surplus G S ≤ (↑(∑ v ∈ residual G S, residualDegree G S v) : ℤ) := by
  rw [residual_degree_identity G S regular independent evenOrder]
  exact le_add_of_nonneg_right (by positivity)

end DegreeCounting

section StateBounds

theorem residualDegree_le (S : Finset V) {d : ℕ} (regular : G.IsRegularOfDegree d) (v : V) :
    residualDegree G S v ≤ d := by
  calc
    residualDegree G S v ≤ degreeIn G univ v :=
      degreeIn_mono G (Finset.subset_univ _) _
    _ = d := (degreeIn_univ G v).trans (regular.degree_eq v)

omit [DecidableEq V] in
/-- Positive regularity pairs all incident edges out of `S` with at most
`d` incident edges per vertex of its boundary. Independence is not needed here. -/
theorem card_le_boundary_card (S : Finset V) {d : ℕ}
    (positive : 0 < d) (regular : G.IsRegularOfDegree d) :
    S.card ≤ (boundary G S).card := by
  have count : crossCount G (boundary G S) S ≤ crossCount G (boundary G S) univ :=
    Finset.sum_le_sum fun v _ => degreeIn_mono G (Finset.subset_univ _) v
  rw [crossCount_comm G (boundary G S) S, crossCount_exposed_to_boundary G S regular,
    crossCount_univ G _ regular] at count
  exact Nat.le_of_mul_le_mul_left count positive

theorem card_independent_le_half_order (S : Finset V) {d : ℕ}
    (positive : 0 < d) (regular : G.IsRegularOfDegree d) (independent : G.IsIndepSet (S : Set V)) :
    S.card ≤ Fintype.card V / 2 := by
  have neighbors := card_le_boundary_card G S positive regular
  have partition := card_partition G S independent
  omega

/-- An actual exposure state of an even-order, positive-regular graph lies in `-m ≤ x ≤ m`. -/
theorem state_bounds (S : Finset V) {d : ℕ}
    (positive : 0 < d) (regular : G.IsRegularOfDegree d) (independent : G.IsIndepSet (S : Set V))
    (evenOrder : 2 ∣ Fintype.card V) :
    0 ≤ slots S ∧ - slots S ≤ surplus G S ∧ surplus G S ≤ slots S := by
  have neighbors : (S.card : ℤ) ≤ (boundary G S).card := by
    exact_mod_cast card_le_boundary_card G S positive regular
  have partition : (S.card : ℤ) + (boundary G S).card + (residual G S).card =
      Fintype.card V := by
    exact_mod_cast card_partition G S independent
  have half : (Fintype.card V : ℤ) = 2 * (↑(Fintype.card V / 2 : ℕ) : ℤ) :=
    double_half_order evenOrder
  unfold surplus slots
  omega

omit [DecidableRel G.Adj] in
theorem slots_insert (S : Finset V) {v : V} (hv : v ∉ S) :
    slots (insert v S) = slots S - 1 := by
  unfold slots
  rw [Finset.card_insert_of_notMem hv]
  push_cast
  ring

theorem surplus_insert (S : Finset V) {v : V} (hv : v ∈ residual G S) :
    surplus G (insert v S) = surplus G S - residualDegree G S v := by
  have card : ((residual G (insert v S)).card : ℤ) + 1 + residualDegree G S v =
      (residual G S).card := by
    exact_mod_cast residual_card_insert_add G S hv
  unfold surplus
  rw [slots_insert S ((mem_residual G).1 hv).1]
  omega

theorem root_surplus (evenOrder : 2 ∣ Fintype.card V) :
    surplus G ∅ = slots (∅ : Finset V) := by
  have half : (Fintype.card V : ℤ) = 2 * (↑(Fintype.card V / 2 : ℕ) : ℤ) :=
    double_half_order evenOrder
  simp only [surplus, slots, residual_empty, Finset.card_univ, Finset.card_empty,
    Nat.cast_zero, sub_zero]
  omega

/-- An independent extension together with the original exposed set is independent. -/
theorem independent_union_of_extension {S T : Finset V} {t : ℕ}
    (independent : G.IsIndepSet (S : Set V)) (extension : T ∈ independentExtensions G S t) :
    G.IsIndepSet ((S ∪ T : Finset V) : Set V) := by
  obtain ⟨available, _, indepT⟩ := (mem_independentExtensions G).1 extension
  rw [independent_iff_noAdj] at independent indepT ⊢
  intro u hu v hv
  rcases Finset.mem_union.1 hu with huS | huT <;> rcases Finset.mem_union.1 hv with hvS | hvT
  · exact independent u huS v hvS
  · exact ((mem_residual G).1 (available hvT)).2 u huS
  · exact fun adj => ((mem_residual G).1 (available huT)).2 v hvS (G.adj_symm adj)
  · exact indepT u huT v hvT

/-- No residual independent set can have cardinality larger than the number of slots. -/
theorem extensionCount_eq_zero_of_slots_lt (S : Finset V) {d t : ℕ}
    (positive : 0 < d) (regular : G.IsRegularOfDegree d)
    (independent : G.IsIndepSet (S : Set V)) (large : slots S < (t : ℤ)) :
    extensionCount G S t = 0 := by
  apply Finset.card_eq_zero.2
  ext T
  simp only [Finset.notMem_empty, iff_false]
  intro extension
  obtain ⟨available, count, _⟩ := (mem_independentExtensions G).1 extension
  have disjoint : Disjoint S T := by
    apply Finset.disjoint_left.2
    exact fun _ hv hvT => ((mem_residual G).1 (available hvT)).1 hv
  have unionBound := card_independent_le_half_order G (S ∪ T) positive regular
    (independent_union_of_extension G independent extension)
  rw [Finset.card_union_of_disjoint disjoint, count] at unionBound
  unfold slots at large
  omega


/-- At the right endpoint `x=m`, the total lower bound in (1)
forces the individual residual degrees to attain the regular degree. -/
theorem residualDegree_eq_at_right_endpoint (S : Finset V) {d : ℕ}
    (regular : G.IsRegularOfDegree d) (independent : G.IsIndepSet (S : Set V))
    (evenOrder : 2 ∣ Fintype.card V) (atRight : surplus G S = slots S)
    {v : V} (hv : v ∈ residual G S) :
    residualDegree G S v = d := by
  have cardAtRight : ((residual G S).card : ℤ) = 2 * slots S := by
    unfold surplus at atRight
    omega
  have integerLower :
      (d : ℤ) * (residual G S).card ≤ (↑(∑ w ∈ residual G S, residualDegree G S w) : ℤ) :=
    calc
      (d : ℤ) * (residual G S).card = 2 * (d : ℤ) * surplus G S := by
        rw [cardAtRight, atRight]
        ring
      _ ≤ _ := twice_surplus_le_residual_degree G S regular independent evenOrder
  have naturalLower : d * (residual G S).card ≤ ∑ w ∈ residual G S, residualDegree G S w := by
    exact_mod_cast integerLower
  have bounds : ∀ w ∈ residual G S, residualDegree G S w ≤ d :=
    fun w _ => residualDegree_le G S regular w
  have constantSum : (∑ _w ∈ residual G S, d) = d * (residual G S).card := by
    simp [Nat.mul_comm]
  have sumsEqual : (∑ w ∈ residual G S, residualDegree G S w) = ∑ _w ∈ residual G S, d :=
    le_antisymm (Finset.sum_le_sum bounds) (constantSum.symm ▸ naturalLower)
  exact (Finset.sum_eq_sum_iff_of_le bounds).1 sumsEqual v hv

end StateBounds

end KiwiLean.R549
