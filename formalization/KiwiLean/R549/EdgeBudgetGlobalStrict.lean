import KiwiLean.R549.EdgeBudgetStrictness
import KiwiLean.R549.RigiditySingleBlock

/-!
# Global excess in the square edge-budget problem

Too many edges give positive excess at the root. When the edge count is
exact but a nonisolated vertex has degree less than d, its neighbor exposes
a positive singleton excess, and the strict coefficient propagates one step.
-/

open scoped BigOperators Polynomial
open Finset Polynomial

namespace KiwiLean.R549

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem empty_independent_for_budget : G.IsIndepSet ((∅ : Finset V) : Set V) := by
  simp [SimpleGraph.isIndepSet_iff]

private theorem budget_initial_slots_exact {d a : ℕ} (budget : EdgeBudgetHypotheses G d a) :
    budgetSlots a (∅ : Finset V) = (↑(Fintype.card V - a : ℕ) : ℤ) := by
  have enough : a ≤ Fintype.card V := by have := twice_budget_le_order G budget; omega
  simp only [budgetSlots, Finset.card_empty, Nat.cast_zero, sub_zero, Nat.cast_sub enough]

private theorem internal_edges_of_empty_exposure :
    internalEdgeCount G (residual G ∅) = G.edgeFinset.card := by
  have noEdges : internalEdgeCount G (∅ : Finset V) = 0 := by
    have count := crossCount_self G (∅ : Finset V)
    simp only [crossCount, Finset.sum_empty] at count
    omega
  have ledger := edgeBudget_residual_edges_eq G ∅ 1 0 (empty_independent_for_budget G)
  simp [edgeBudgetExcess, boundaryDegreeDeficiency, noEdges] at ledger
  rw [residual_empty]
  exact_mod_cast ledger

omit [DecidableEq V] in
private theorem root_excess_positive_of_more_edges (d a : ℕ)
    (more : d * a < G.edgeFinset.card) : 0 < edgeBudgetExcess G d a ∅ := by
  have slack : (d : ℤ) * a < G.edgeFinset.card := by exact_mod_cast more
  have boundaryEdges : (0 : ℤ) ≤ internalEdgeCount G (boundary G ∅) := by positivity
  unfold edgeBudgetExcess
  have noDeficiency : boundaryDegreeDeficiency G d ∅ = 0 := by simp [boundaryDegreeDeficiency]
  rw [noDeficiency, add_zero]
  exact add_pos_of_pos_of_nonneg (sub_pos.2 slack) boundaryEdges

private theorem square_root_envelope {d k : ℕ} (budget : EdgeBudgetHypotheses G d (k * d))
    (someBlocks : 0 < k) :
    envelope d (Fintype.card V - k * d) (↑(k * d : ℕ) : ℤ) =
      u ^ (Fintype.card V - 2 * k * d) * block d ^ k := by
  have feasible : 2 * (k * d) ≤ Fintype.card V := twice_budget_le_order G budget
  have lower : d ≤ k * d := by simpa using Nat.mul_le_mul_right d someBlocks
  have latticeAdmissible : k * d ≤ Fintype.card V - k * d := by omega
  have enoughSlots := lower.trans latticeAdmissible
  rw [envelope_lattice budget.degreePositive enoughSlots latticeAdmissible, lattice,
    Nat.mul_assoc]
  congr 2
  omega

/-- If the budget threshold is strict, every eligible coefficient of
degree at least two is strictly below the square-budget extremizer. -/
theorem edge_budget_square_strict_of_extra_edges {d k t : ℕ}
    (positive : 0 < d) (maxDegree : G.maxDegree ≤ d)
    (extraEdges : k * d ^ 2 < G.edgeFinset.card)
    (atLeastTwo : 2 ≤ t) (within : t ≤ Fintype.card V - k * d) :
    (independentSetCount G t : ℚ) < (u ^ (Fintype.card V - 2 * k * d) * block d ^ k).coeff t := by
  by_cases noBlocks : k = 0
  · subst k
    have edgePositive : 0 < G.edgeFinset.card := by simpa using extraEdges
    have residualEnough : t ≤ (residual G ∅).card := by simpa using within
    have count := extensionCount_lt_choose_of_residualEdge G ∅ atLeastTwo residualEnough
      (by rwa [internal_edges_of_empty_exposure])
    rw [residual_empty, Finset.card_univ] at count
    simp only [mul_zero, zero_mul, Nat.sub_zero, pow_zero, mul_one, coeff_u_pow]
    exact_mod_cast count
  · have more : d * (k * d) < G.edgeFinset.card := by
      rwa [show d * (k * d) = k * d ^ 2 by ring]
    have budget : EdgeBudgetHypotheses G d (k * d) := ⟨positive, maxDegree, more.le⟩
    have feasible := twice_budget_le_order G budget
    have lower : d ≤ k * d := by
      simpa using Nat.mul_le_mul_right d (Nat.pos_of_ne_zero noBlocks)
    have enoughSlots : d ≤ Fintype.card V - k * d := by omega
    have nonnegative : 0 ≤ budgetSurplus G (k * d) ∅ := by
      rw [budget_root_surplus]
      positivity
    have strict := edge_budget_strict_of_positive_excess G ∅ budget
      (empty_independent_for_budget G) (budget_initial_slots_exact G budget) enoughSlots
      nonnegative (root_excess_positive_of_more_edges G d (k * d) more) atLeastTwo within
    rw [budget_root_surplus, square_root_envelope G budget (Nat.pos_of_ne_zero noBlocks)] at strict
    exact strict

omit [DecidableEq V] in
/-- An underfull vertex forces strictly fewer than d times n incidences,
so exact square edge count leaves at least one extra available slot. -/
private theorem order_gt_twice_square_side_of_underfull {d k : ℕ}
    (budget : EdgeBudgetHypotheses G d (k * d)) (edgeEq : G.edgeFinset.card = k * d ^ 2)
    {w : V} (underfull : G.degree w < d) : 2 * (k * d) < Fintype.card V := by
  have sumStrict : (∑ v : V, G.degree v) < ∑ _v : V, d :=
    Finset.sum_lt_sum (fun v _ => EdgeBudgetHypotheses.degree_le G budget v) ⟨w, Finset.mem_univ _, underfull⟩
  have constantSum : (∑ _v : V, d) = Fintype.card V * d := by simp
  rw [G.sum_degrees_eq_twice_card_edges, edgeEq, constantSum] at sumStrict
  apply Nat.lt_of_mul_lt_mul_right
  calc
    (2 * (k * d)) * d = 2 * (k * d ^ 2) := by ring
    _ < _ := sumStrict

omit [DecidableEq V] in
private theorem singleton_budget_excess_of_underfull_boundary {d a : ℕ}
    (budget : EdgeBudgetHypotheses G d a) {v w : V} (adjacent : G.Adj v w)
    (underfull : G.degree w < d) : 0 < edgeBudgetExcess G d a {v} := by
  have wInBoundary : w ∈ boundary G {v} := (mem_boundary G).2 ⟨v, by simp, adjacent⟩
  have gapPositive : 0 < (d : ℤ) - G.degree w := sub_pos.2 (by exact_mod_cast underfull)
  have deficitPositive : 0 < boundaryDegreeDeficiency G d {v} := by
    unfold boundaryDegreeDeficiency
    exact gapPositive.trans_le
      (Finset.single_le_sum (f := fun j => (d : ℤ) - G.degree j)
        (fun j _ => sub_nonneg.2 (by exact_mod_cast EdgeBudgetHypotheses.degree_le G budget j))
        wInBoundary)
  have slack : (d : ℤ) * a ≤ G.edgeFinset.card := by exact_mod_cast budget.edgeLowerBound
  unfold edgeBudgetExcess
  exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (sub_nonneg.2 slack) deficitPositive)
    (by positivity)

/-- Strictness at one singleton propagates one degree higher at the
budget root whenever its surplus is strictly inside the parent range.
No positive root excess is assumed. -/
theorem edge_budget_root_strict_of_singleton {d a k : ℕ} (budget : EdgeBudgetHypotheses G d a)
    (room : d < Fintype.card V - a) (interior : a < Fintype.card V - a) (v : V)
    (singletonStrict : (extensionCount G {v} k : ℚ) <
      (envelope d (Fintype.card V - a - 1) (budgetSurplus G a {v})).coeff k) :
    (independentSetCount G (k + 1) : ℚ) <
      (envelope d (Fintype.card V - a) (a : ℤ)).coeff (k + 1) := by
  let m := Fintype.card V - a
  let R := residual G ∅
  let hi := (envelope d (m - 1) (a : ℤ)).coeff k
  let lo := (envelope d (m - 1) ((a : ℤ) - d)).coeff k
  let weight := fun w => (residualDegree G ∅ w : ℚ) / d
  let value := fun (w : V) => (extensionCount G (insert w (∅ : Finset V)) k : ℚ)
  let chordValue := fun w => (1 - weight w) * hi + weight w * lo
  have rootIndependent := empty_independent_for_budget G
  have rootSlotValue : budgetSlots a (∅ : Finset V) = (m : ℤ) := budget_initial_slots_exact G budget
  have aNonneg : (0 : ℤ) ≤ a := by positivity
  have childLarge : d ≤ m - 1 := by omega
  have aInChild : (a : ℤ) ≤ ((m - 1 : ℕ) : ℤ) := by omega
  have endpointOrder : lo ≤ hi :=
    envelope_mono (a := (a : ℤ) - d) (b := (a : ℤ)) budget.degreePositive childLarge (by omega) k
  have childBound : ∀ w ∈ R, value w ≤
      (envelope d (m - 1) (budgetSurplus G a (insert w ∅))).coeff k := by
    intro w hw
    have childIndependent := independent_insert_of_mem_residual G rootIndependent hw
    have childSlots : budgetSlots a (insert w (∅ : Finset V)) = ((m - 1 : ℕ) : ℤ) := by
      rw [budget_slots_insert a (∅ : Finset V) ((mem_residual G).1 hw).1, rootSlotValue]
      omega
    have childFloor : -(d : ℤ) ≤ budgetSurplus G a (insert w ∅) := by
      have degreeCast : (residualDegree G ∅ w : ℤ) ≤ (d : ℤ) := by
        exact_mod_cast budget_residualDegree_le G ∅ budget w
      rw [budget_surplus_insert G a ∅ rootIndependent hw, budget_root_surplus]
      omega
    exact extensionCount_le_actual_envelope_of_geometry G (edgeBudgetResidualGeometry G budget)
      (insert w ∅) budget.degreePositive childIndependent childSlots childLarge childFloor k
  have eachChord : ∀ w ∈ R,
      (envelope d (m - 1) (budgetSurplus G a (insert w ∅))).coeff k ≤ chordValue w := by
    intro w hw
    let ell := residualDegree G ∅ w
    have ellUpper : (ell : ℤ) ≤ (d : ℤ) := by
      exact_mod_cast budget_residualDegree_le G ∅ budget w
    have child := budget_surplus_insert G a ∅ rootIndependent hw
    rw [budget_root_surplus] at child
    have chord := (concreteEnvelopeFacts budget.degreePositive).chord_coeff childLarge (a : ℤ)
      (ell : ℤ) aNonneg aInChild (by positivity) ellUpper k
    simpa only [child, chordValue, weight, hi, lo, ell, Int.cast_natCast, Polynomial.coeff_add,
      Polynomial.coeff_smul, smul_eq_mul] using chord
  have hv : v ∈ R := by simp [R]
  have chosenStrict : value v < (envelope d (m - 1) (budgetSurplus G a (insert v ∅))).coeff k := by
    simpa [value, m] using singletonStrict
  have strictSum : (∑ w ∈ R, value w) < ∑ w ∈ R, chordValue w :=
    Finset.sum_lt_sum (fun w hw => (childBound w hw).trans (eachChord w hw))
      ⟨v, hv, chosenStrict.trans_le (eachChord v hv)⟩
  have normalized := budget_residual_normalized_mass G ∅ budget rootIndependent
  rw [budget_root_surplus] at normalized
  have nonnegExcess : 0 ≤ budgetNormalizedExcess G d a (∅ : Finset V) := by
    have eta : (0 : ℚ) ≤ edgeBudgetExcess G d a (∅ : Finset V) := by
      exact_mod_cast edgeBudgetExcess_nonneg G budget ∅
    unfold budgetNormalizedExcess
    positivity
  have lowerMass : 2 * (a : ℚ) ≤ ∑ v ∈ R, weight v := by
    change 2 * (a : ℚ) ≤ ∑ v ∈ residual G ∅, (residualDegree G ∅ v : ℚ) / d
    rw [normalized]
    exact le_add_of_nonneg_right nonnegExcess
  have rSize := budget_residual_card_eq_slots_add_surplus G a ∅ rootIndependent
  rw [rootSlotValue, budget_root_surplus] at rSize
  have rSizeQ : (R.card : ℚ) = (m : ℚ) + (a : ℚ) := by exact_mod_cast rSize
  have chordSum : (∑ w ∈ R, chordValue w) ≤ ((m : ℚ) - a) * hi + (2 * (a : ℚ)) * lo := by
    have summed := sum_chord_le_of_lower_mass R chordValue weight lo hi _ endpointOrder
      (fun _ _ => le_rfl) lowerMass
    calc
      _ ≤ ((R.card : ℚ) - 2 * (a : ℚ)) * hi + (2 * (a : ℚ)) * lo := summed
      _ = _ := by rw [rSizeQ]; ring
  have step := oneStepEnvelope (m := m) budget.degreePositive room (x := (a : ℤ)) aNonneg
    (by omega) k
  have numeric :
      ((m : ℚ) - a) * hi + (2 * (a : ℚ)) * lo ≤
        (envelope d m (a : ℤ)).coeff (k + 1) * ((k : ℚ) + 1) := by
    simpa only [hi, lo, Polynomial.coeff_add, Polynomial.coeff_smul, smul_eq_mul,
      Polynomial.coeff_derivative, Int.cast_natCast] using step
  have marked : (extensionCount G ∅ (k + 1) : ℚ) * ((k : ℚ) + 1) = ∑ w ∈ R, value w := by
    change (extensionCount G ∅ (k + 1) : ℚ) * ((k : ℚ) + 1) =
      ∑ w ∈ residual G ∅, (extensionCount G (insert w ∅) k : ℚ)
    exact_mod_cast ((Nat.mul_comm _ _).trans (marked_extension_count G ∅ k))
  have strict := (strictSum.trans_le chordSum).trans_le numeric
  rw [← marked] at strict
  exact lt_of_mul_lt_mul_right strict (by positivity)

/-- At exact square budget, a positive but underfull degree yields
strictness for every coefficient of degree 3 through n-k*d. -/
theorem edge_budget_square_strict_of_underfull {d k t : ℕ}
    (positive : 0 < d) (maxDegree : G.maxDegree ≤ d) (blocksPositive : 0 < k)
    (edgeEq : G.edgeFinset.card = k * d ^ 2)
    (underfull : ∃ w : V, 0 < G.degree w ∧ G.degree w < d)
    (atLeastThree : 3 ≤ t) (within : t ≤ Fintype.card V - k * d) :
    (independentSetCount G t : ℚ) < (u ^ (Fintype.card V - 2 * k * d) * block d ^ k).coeff t := by
  let a := k * d
  let m := Fintype.card V - a
  have budget : EdgeBudgetHypotheses G d a :=
    ⟨positive, maxDegree, by rw [edgeEq, show d * a = k * d ^ 2 by dsimp [a]; ring]⟩
  obtain ⟨w, wPositive, wUnderfull⟩ := underfull
  have extraRoom : 2 * a < Fintype.card V :=
    order_gt_twice_square_side_of_underfull G budget edgeEq wUnderfull
  have aEnough : d ≤ a := by simpa [a] using Nat.mul_le_mul_right d blocksPositive
  have interior : a < m := by dsimp [m]; omega
  have rootLarge : d < m := aEnough.trans_lt interior
  have neighborExists : (G.neighborFinset w).Nonempty :=
    Finset.card_pos.1 (by simpa only [SimpleGraph.card_neighborFinset_eq_degree] using wPositive)
  obtain ⟨v, neighbor⟩ := neighborExists
  have adjacent : G.Adj v w := G.adj_symm ((G.mem_neighborFinset w v).1 neighbor)
  have singletonExcess := singleton_budget_excess_of_underfull_boundary G budget adjacent wUnderfull
  have rootIndependent := empty_independent_for_budget G
  have vRoot : v ∈ residual G ∅ := by simp
  have firstIndependent : G.IsIndepSet (({v} : Finset V) : Set V) := by
    simp [SimpleGraph.isIndepSet_iff]
  have singletonSlots : budgetSlots a ({v} : Finset V) = ((m - 1 : ℕ) : ℤ) := by
    have child := budget_slots_insert a (∅ : Finset V) ((mem_residual G).1 vRoot).1
    rw [budget_initial_slots_exact G budget] at child
    simpa [m, Nat.cast_sub (by omega : 1 ≤ m)] using child
  have singletonX : budgetSurplus G a {v} = (a : ℤ) - residualDegree G ∅ v := by
    simpa using budget_surplus_insert G a ∅ rootIndependent vRoot
  have ell : (residualDegree G ∅ v : ℤ) ≤ (d : ℤ) := by
    exact_mod_cast budget_residualDegree_le G ∅ budget v
  have singletonNonnegative : 0 ≤ budgetSurplus G a {v} := by rw [singletonX]; omega
  let j := t - 1
  change t ≤ m at within
  have singleStrict := edge_budget_strict_of_positive_excess G {v} budget firstIndependent
    singletonSlots (by omega) singletonNonnegative singletonExcess (t := j) (by omega) (by omega)
  have rootStrict := edge_budget_root_strict_of_singleton G budget rootLarge interior v singleStrict
  have index : j + 1 = t := by dsimp [j]; omega
  rw [index, square_root_envelope G budget blocksPositive] at rootStrict
  exact rootStrict

end KiwiLean.R549
