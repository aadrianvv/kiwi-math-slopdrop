import KiwiLean.R549.RigidityResidual
import KiwiLean.R549.RigidityBoundary
import KiwiLean.R549.ExceptionalTwoRegular

/-!
# Rigidity witnesses reach the root coefficient

A triangle exposes a singleton with a boundary edge. A neighborhood-pair
witness exposes an independent pair with a boundary edge. Each strict child
coefficient propagates one degree higher. The two-regular order-eight case
uses the exact two-slot marked-count bound instead of the large-order gain.
-/

open scoped Polynomial
open Finset Polynomial

namespace KiwiLean.R549

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

local notation "M" => (Fintype.card V / 2)

omit [DecidableEq V] in
private theorem half_order_facts {d : ℕ} (positive : 0 < d)
    (divisible : 2 * d ∣ Fintype.card V) :
    2 ∣ Fintype.card V ∧ M = (Fintype.card V / (2 * d)) * d := by
  obtain ⟨j, order⟩ := divisible
  refine ⟨⟨j * d, by rw [order]; ac_rfl⟩, ?_⟩
  have blockCount : Fintype.card V / (2 * d) = j := by
    rw [order, Nat.mul_comm (2 * d) j]
    exact Nat.mul_div_cancel _ (by omega)
  rw [blockCount, order, show 2 * d * j = (j * d) * 2 by ac_rfl]
  exact Nat.mul_div_cancel _ (by decide)

private theorem root_exposure_data (evenOrder : 2 ∣ Fintype.card V) :
    G.IsIndepSet ((∅ : Finset V) : Set V) ∧ slots (∅ : Finset V) = (↑(M : ℕ) : ℤ) ∧
      surplus G ∅ = (↑(M : ℕ) : ℤ) := by
  have mEq : slots (∅ : Finset V) = (↑(M : ℕ) : ℤ) := by simp [slots]
  exact ⟨by simp [SimpleGraph.isIndepSet_iff], mEq, (root_surplus G evenOrder).trans mEq⟩

private theorem singleton_exposure_data {d : ℕ} (regular : G.IsRegularOfDegree d)
    (evenOrder : 2 ∣ Fintype.card V) (positiveSlots : 0 < M) (v : V) :
    G.IsIndepSet (({v} : Finset V) : Set V) ∧ slots ({v} : Finset V) = (↑(M - 1 : ℕ) : ℤ) ∧
      (↑(M : ℕ) : ℤ) - (d : ℤ) ≤ surplus G {v} := by
  obtain ⟨rootIndependent, rootSlots, rootX⟩ := root_exposure_data G evenOrder
  have hv : v ∈ residual G ∅ := by simp
  have first := child_exposure_data G ∅ regular rootIndependent rootSlots positiveSlots
    (by rw [rootX]; positivity) hv
  have degreeBound : (residualDegree G ∅ v : ℤ) ≤ (d : ℤ) := by
    exact_mod_cast residualDegree_le G ∅ regular v
  have coordinate : surplus G {v} = (↑(M : ℕ) : ℤ) - (residualDegree G ∅ v : ℤ) := by
    simpa [rootX] using surplus_insert G ∅ hv
  exact ⟨by simp [SimpleGraph.isIndepSet_iff], by simpa using first.2.1,
    by rw [coordinate]; omega⟩

private theorem available_second_of_nonadjacent {v w : V} (wv : w ≠ v) (notAdj : ¬ G.Adj w v) :
    w ∈ residual G {v} := by
  refine (mem_residual G).2 ⟨by simpa using wv, ?_⟩
  intro u hu adjacent
  rw [Finset.mem_singleton.1 hu] at adjacent
  exact notAdj (G.adj_symm adjacent)

private theorem pair_exposure_data {d : ℕ} (positive : 0 < d) (regular : G.IsRegularOfDegree d)
    (evenOrder : 2 ∣ Fintype.card V) (twoDegrees : 2 * d ≤ M)
    {v w : V} (available : w ∈ residual G {v}) :
    G.IsIndepSet ((insert w {v} : Finset V) : Set V) ∧
      slots (insert w {v}) = (↑(M - 2 : ℕ) : ℤ) ∧ 0 ≤ surplus G (insert w {v}) := by
  obtain ⟨firstIndependent, firstSlots, firstX⟩ :=
    singleton_exposure_data G regular evenOrder (by omega) v
  have firstNonnegative : 0 ≤ surplus G {v} := by omega
  obtain ⟨independent, slotsValue, _⟩ := child_exposure_data G {v} regular firstIndependent
    firstSlots (by omega) firstNonnegative available
  refine ⟨independent, by simpa only [Nat.sub_sub] using slotsValue, ?_⟩
  have degreeBound : (residualDegree G {v} w : ℤ) ≤ (d : ℤ) :=
    by exact_mod_cast residualDegree_le G {v} regular w
  rw [surplus_insert G {v} available]
  omega

omit [DecidableEq V] in
private theorem two_degrees_of_large_order {d : ℕ} (positive : 0 < d)
    (divisible : 2 * d ∣ Fintype.card V) (largeOrder : d + 3 ≤ M) :
    2 * d ≤ M := by
  have half := (half_order_facts (V := V) positive divisible).2
  have blocks : 2 ≤ Fintype.card V / (2 * d) := by
    by_contra few
    have choicesOfSmall : ∀ q : ℕ, ¬ 2 ≤ q → q = 0 ∨ q = 1 := by
      intro q hq
      omega
    rcases choicesOfSmall _ few with h | h
    · simp [h] at half
      omega
    · simp [h] at half
      omega
  exact (Nat.mul_le_mul_right d blocks).trans_eq half.symm

private theorem root_envelope_coeff {d : ℕ} (positive : 0 < d)
    (divisible : 2 * d ∣ Fintype.card V) (t : ℕ) :
    (envelope d M (surplus G ∅)).coeff t =
      (((2 : ℚ[X]) * (1 + X) ^ d - 1) ^ (Fintype.card V / (2 * d))).coeff t := by
  obtain ⟨evenOrder, half⟩ := half_order_facts (V := V) positive divisible
  rw [(root_exposure_data G evenOrder).2.2, half]
  simpa only [block, u] using congrArg (fun p : RatPoly => p.coeff t)
    (envelope_untouched_blocks positive (Fintype.card V / (2 * d)))

private theorem strict_root_of_singleton {d k : ℕ} (positive : 0 < d)
    (regular : G.IsRegularOfDegree d) (divisible : 2 * d ∣ Fintype.card V) (large : d < M)
    (v : V)
    (firstStrict : (extensionCount G {v} k : ℚ) < (envelope d (M - 1) (surplus G {v})).coeff k) :
    (independentSetCount G (k + 1) : ℚ) <
      (((2 : ℚ[X]) * (1 + X) ^ d - 1) ^ (Fintype.card V / (2 * d))).coeff (k + 1) := by
  have evenOrder := (half_order_facts (V := V) positive divisible).1
  obtain ⟨rootIndependent, rootSlots, rootX⟩ := root_exposure_data G evenOrder
  have hv : v ∈ residual G ∅ := by simp
  have rootNonnegative : 0 ≤ surplus G ∅ := by rw [rootX]; positivity
  have rootStrict := residual_count_strict_of_child G ∅ positive regular rootIndependent evenOrder
    rootSlots large rootNonnegative hv (by simpa using firstStrict)
  rw [root_envelope_coeff G positive divisible] at rootStrict
  exact rootStrict

private theorem strict_singleton_of_pair {d k : ℕ} (positive : 0 < d)
    (regular : G.IsRegularOfDegree d) (evenOrder : 2 ∣ Fintype.card V)
    (twoDegrees : 2 * d ≤ M) (large : d < M - 1)
    {v w : V} (available : w ∈ residual G {v})
    (secondStrict : (extensionCount G (insert w {v}) k : ℚ) <
      (envelope d (M - 2) (surplus G (insert w {v}))).coeff k) :
    (extensionCount G {v} (k + 1) : ℚ) < (envelope d (M - 1) (surplus G {v})).coeff (k + 1) := by
  obtain ⟨firstIndependent, firstSlots, firstX⟩ :=
    singleton_exposure_data G regular evenOrder (by omega) v
  exact residual_count_strict_of_child G {v} positive regular firstIndependent evenOrder
    firstSlots large (by omega) available (by simpa only [Nat.sub_sub] using secondStrict)

/-- A triangle gives a strict root coefficient in every degree `4 ≤ t ≤ n/2`
when two lower-derivative levels have enough slots. -/
theorem triangleWitness_strict_largeOrder {d t : ℕ} (positive : 0 < d)
    (regular : G.IsRegularOfDegree d) (divisible : 2 * d ∣ Fintype.card V)
    (largeOrder : d + 3 ≤ M) (lower : 4 ≤ t) (upper : t ≤ M) (triangle : TriangleWitness G) :
    (independentSetCount G t : ℚ) <
      (((2 : ℚ[X]) * (1 + X) ^ d - 1) ^ (Fintype.card V / (2 * d))).coeff t := by
  obtain ⟨v, boundaryPositive⟩ := (triangleWitness_iff_boundary_singleton_edge G).1 triangle
  have evenOrder := (half_order_facts (V := V) positive divisible).1
  obtain ⟨firstIndependent, firstSlots, firstX⟩ :=
    singleton_exposure_data G regular evenOrder (by omega) v
  let k := t - 2
  have firstStrict := residual_count_strict_of_boundary_edge G {v} positive regular firstIndependent
    evenOrder firstSlots (by omega) (by omega) boundaryPositive (k := k) (by omega) (by omega)
  have rootStrict := strict_root_of_singleton G positive regular divisible (by omega) v firstStrict
  have index : k + 1 + 1 = t := by dsimp [k]; omega
  rwa [index] at rootStrict

/-- An independent pair with a boundary edge gives a strict coefficient
two exposure steps above the pair, for every `4 ≤ t ≤ n/2` in the large-order range. -/
theorem neighborhoodPairWitness_strict_largeOrder {d t : ℕ} (positive : 0 < d)
    (regular : G.IsRegularOfDegree d) (divisible : 2 * d ∣ Fintype.card V)
    (largeOrder : d + 3 ≤ M) (lower : 4 ≤ t) (upper : t ≤ M) (pair : NeighborhoodPairWitness G) :
    (independentSetCount G t : ℚ) <
      (((2 : ℚ[X]) * (1 + X) ^ d - 1) ^ (Fintype.card V / (2 * d))).coeff t := by
  obtain ⟨w, v, different, notAdj, boundaryPositive⟩ :=
    (neighborhoodPairWitness_iff_boundary_pair_edge G).1 pair
  have available := available_second_of_nonadjacent G different notAdj
  have evenOrder := (half_order_facts (V := V) positive divisible).1
  have twoDegrees := two_degrees_of_large_order (V := V) positive divisible largeOrder
  obtain ⟨secondIndependent, secondSlots, secondX⟩ :=
    pair_exposure_data G positive regular evenOrder twoDegrees available
  let k := t - 3
  have secondStrict := residual_count_strict_of_boundary_edge G (insert w {v}) positive regular
    secondIndependent evenOrder secondSlots (by omega) secondX boundaryPositive (k := k)
    (by omega) (by omega)
  have firstStrict := strict_singleton_of_pair G positive regular evenOrder twoDegrees
    (by omega) available secondStrict
  have rootStrict := strict_root_of_singleton G positive regular divisible (by omega) v firstStrict
  have index : k + 1 + 1 + 1 = t := by dsimp [k]; omega
  rwa [index] at rootStrict

/-- At the one exceptional order the same witness transport applies;
only the depth-two local estimate switches to the actual two-slot count. -/
theorem strict_degree_four_of_two_regular_eight
    (regular : G.IsRegularOfDegree 2) (order : Fintype.card V = 8)
    (noBlocks : ¬ BalancedBipartiteBlocks G 2) :
    (independentSetCount G 4 : ℚ) <
      (((2 : ℚ[X]) * (1 + X) ^ (2 : ℕ) - 1) ^ (Fintype.card V / (2 * 2))).coeff 4 := by
  have positive : 0 < (2 : ℕ) := by decide
  have Mfour : M = 4 := by rw [order]
  have evenOrder : 2 ∣ Fintype.card V := by rw [order]; decide
  have divisible : 2 * (2 : ℕ) ∣ Fintype.card V := by rw [order]; decide
  have twoDegrees : 2 * (2 : ℕ) ≤ M := by omega
  by_cases triangle : TriangleWitness G
  · obtain ⟨v, boundaryPositive⟩ := (triangleWitness_iff_boundary_singleton_edge G).1 triangle
    obtain ⟨firstIndependent, firstSlots, firstX⟩ :=
      singleton_exposure_data G regular evenOrder (by omega) v
    have firstStrict := residual_count_strict_of_boundary_edge G {v} positive regular firstIndependent
      evenOrder firstSlots (by omega) (by omega) boundaryPositive (k := 2) (by decide) (by omega)
    exact strict_root_of_singleton G positive regular divisible (by omega) v firstStrict
  · have pair : NeighborhoodPairWitness G := by
      by_contra notPair
      exact noBlocks ((balancedBlocks_iff_noWitnesses (G := G) positive regular).2 ⟨triangle, notPair⟩)
    obtain ⟨w, v, different, notAdj, boundaryPositive⟩ :=
      (neighborhoodPairWitness_iff_boundary_pair_edge G).1 pair
    have available := available_second_of_nonadjacent G different notAdj
    obtain ⟨secondIndependent, secondSlots, secondX⟩ :=
      pair_exposure_data G positive regular evenOrder twoDegrees available
    have slotTwo : slots (insert w {v}) = 2 := by rw [secondSlots, Mfour]; decide
    have secondStrict := exceptional_two_slot_strict G (insert w {v}) regular secondIndependent
      evenOrder slotTwo secondX boundaryPositive
    have firstStrict := strict_singleton_of_pair G positive regular evenOrder twoDegrees (by omega)
      available (by simpa [Mfour] using secondStrict)
    exact strict_root_of_singleton G positive regular divisible (by omega) v firstStrict

end KiwiLean.R549
