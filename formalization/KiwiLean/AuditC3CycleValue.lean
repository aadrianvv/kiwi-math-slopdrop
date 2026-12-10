module

public import KiwiLean.AuditC3Extremal
public import KiwiLean.AuditC3Graph
public import KiwiLean.AuditC3Stars
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The exact equality criterion in the iid-label model on cycles with three leaves per center. -/

@[expose] public section
namespace KiwiLean.AuditC3

open SimpleGraph Finset

/-- At any center of the canonical cycle, the actual group contribution is the
integral with the exact overlap of the two neighboring center tests. -/
theorem cycle_groupMass_eq_extremal (n : ℕ) (i : Fin (n+3)) :
    groupMass (threeLeafCycle (n+3)) (chosenProbability (threeLeafCycle (n+3))) (.inl i) =
      extremalGroupMass (cycleLeftTest n i ∪ cycleRightTest n i).card := by
  let G := threeLeafCycle (n+3)
  refine groupMass_eq_extremal_of_flags G (chosenProbability G)
    (chosenProbability_eq_bernoulli G (.inl i)) (cycle_coreNeighbors_eq n i)
    (card_cycleLeftTest n i) (card_cycleRightTest n i) ?_ ?_ ?_
  · rw [cycle_leafNeighbors_eq, card_cycleOwnLeaves]
  · rw [cycle_leafNeighbors_eq]
    exact cycleLeftTest_disjoint_leaves n i
  · rw [cycle_leafNeighbors_eq]
    exact cycleRightTest_disjoint_leaves n i

private theorem cycle_localBudget (n : ℕ) (i : Fin (n+3)) :
    localBudget (threeLeafCycle (n+3)) sharp (fun _ _ => 0) (.inl i) = 4*sharp := by
  norm_num [localBudget, groupSize, edgeCharge]
  ring

private theorem cycle_groupMass_bounds (n : ℕ) (i : Fin (n+3)) :
    let G := threeLeafCycle (n+3)
    groupMass G (chosenProbability G) (.inl i) ≤ localBudget G sharp (fun _ _ => 0) (.inl i) ∧
    (groupMass G (chosenProbability G) (.inl i) = localBudget G sharp (fun _ _ => 0) (.inl i)
      ↔ 2 ≤ n) := by
  dsimp only
  rw [cycle_groupMass_eq_extremal, cycle_localBudget]
  have hk : (cycleLeftTest n i ∪ cycleRightTest n i).card ≤ 10 := by
    have h := Finset.card_union_le (cycleLeftTest n i) (cycleRightTest n i)
    simpa only [card_cycleLeftTest, card_cycleRightTest] using h
  obtain ⟨hle,he⟩ := extremalGroupMass_eq_iff hk
  exact ⟨hle, he.trans (card_union_cycleTests_eq_ten_iff n i)⟩

private theorem cycle_expectedDistinct_bounds (n : ℕ) :
    expectedDistinct (threeLeafCycle (n+3)) ≤
      sharp * (Fintype.card (Fin (n+3) ⊕ (Fin (n+3) × Fin 3)) : ℝ) ∧
    (expectedDistinct (threeLeafCycle (n+3)) =
      sharp * (Fintype.card (Fin (n+3) ⊕ (Fin (n+3) × Fin 3)) : ℝ) ↔ 2 ≤ n) := by
  let G := threeLeafCycle (n+3)
  have hn : 3 ≤ Fintype.card (Fin (n+3) ⊕ (Fin (n+3) × Fin 3)) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have hleaf : ∀ v, G.degree v = 1 → chosenProbability G v = 1/2 :=
    fun _ hv => chosenProbability_leaf G hv
  have hzero : ∀ a b : ℕ, (0:ℝ) = -0 := by simp
  have hlocal : ∀ v ∈ coreVertices G,
      groupMass G (chosenProbability G) v ≤ localBudget G sharp (fun _ _ => 0) v := by
    intro v hv
    rcases v with i | ⟨i,a⟩
    · exact (cycle_groupMass_bounds n i).1
    · have h := (mem_coreVertices G).mp hv
      have he : G.degree (Sum.inr (i,a)) = 1 := cycle_degree_leaf n i a
      omega
  rw [expectedDistinct_eq]
  refine ⟨sum_probability_le_of_local G (cycle_connected n) hn (chosenProbability G)
    sharp (fun _ _ => 0) hzero hleaf hlocal, ?_⟩
  refine (sum_probability_eq_iff_local_eq G (cycle_connected n) hn (chosenProbability G)
    sharp (fun _ _ => 0) hzero hleaf hlocal).trans ?_
  constructor
  · intro he
    have h0 : Sum.inl (0 : Fin (n+3)) ∈ coreVertices G :=
      (mem_coreVertices G).mpr (by
        change 2 ≤ (threeLeafCycle (n+3)).degree (Sum.inl (0 : Fin (n+3)))
        rw [cycle_degree_center]
        decide)
    exact (cycle_groupMass_bounds n 0).2.mp (he _ h0)
  · intro hn v hv
    rcases v with i | ⟨i,a⟩
    · exact (cycle_groupMass_bounds n i).2.mpr hn
    · have h := (mem_coreVertices G).mp hv
      have he : G.degree (Sum.inr (i,a)) = 1 := cycle_degree_leaf n i a
      omega

/-- A genuine cycle with its three leaves per center satisfies the sharp expectation bound. -/
theorem expectedDistinct_threeLeafCycle_le {n : ℕ} (hn : 3 ≤ n) :
    expectedDistinct (threeLeafCycle n) ≤
      sharp * (Fintype.card (Fin n ⊕ (Fin n × Fin 3)) : ℝ) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3, by omega⟩
  exact (cycle_expectedDistinct_bounds k).1

/-- In the iid-label model the decorated cycle attains equality exactly for length at least five. -/
theorem expectedDistinct_threeLeafCycle_eq_iff {n : ℕ} (hn : 3 ≤ n) :
    expectedDistinct (threeLeafCycle n) =
      sharp * (Fintype.card (Fin n ⊕ (Fin n × Fin 3)) : ℝ) ↔ 5 ≤ n := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3, by omega⟩
  exact (cycle_expectedDistinct_bounds k).2.trans (by omega)

#print axioms cycle_groupMass_eq_extremal
#print axioms expectedDistinct_threeLeafCycle_le
#print axioms expectedDistinct_threeLeafCycle_eq_iff

end KiwiLean.AuditC3
