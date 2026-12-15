import KiwiLean.R549.FiniteCounting
import KiwiLean.R549.Envelope

/-!
# R549: the exceptional degree-two, two-slot leaf

A positive boundary edge lowers the two-extension count even at m=d=2,
where the usual derivative-step estimate is not available. The proof
uses the actual marked extension count, not a graph classification.
-/

namespace KiwiLean.R549

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Counting ordered pairs in the residual set: distinguish a vertex,
then partition its possible second vertices into neighbors and nonneighbors. -/
theorem two_extension_ledger (S : Finset V) :
    2 * extensionCount G S 2 + (∑ v ∈ residual G S, residualDegree G S v) +
      (residual G S).card = (residual G S).card * (residual G S).card := by
  have marked :
      2 * extensionCount G S 2 = ∑ v ∈ residual G S, (residual G (insert v S)).card := by
    simpa only [extensionCount_one] using marked_extension_count G S 1
  calc
    _ = ∑ v ∈ residual G S, ((residual G (insert v S)).card + 1 + residualDegree G S v) := by
      rw [marked, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      ac_rfl
    _ = (residual G S).card * (residual G S).card := by
      rw [Finset.sum_congr rfl fun v hv => residual_card_insert_add G S hv]
      simp

/-- In a two-regular graph at two slots and nonnegative surplus, every
internal boundary edge costs at least one degree-two extension compared
with the envelope. -/
theorem exceptional_two_slot_gap (S : Finset V)
    (regular : G.IsRegularOfDegree 2) (independent : G.IsIndepSet (S : Set V))
    (evenOrder : 2 ∣ Fintype.card V) (slotTwo : slots S = 2)
    (nonnegative : 0 ≤ surplus G S) :
    (extensionCount G S 2 : ℚ) + (internalEdgeCount G (boundary G S) : ℚ) ≤
      (envelope 2 2 (surplus G S)).coeff 2 := by
  have surplusLe : surplus G S ≤ 2 := slotTwo ▸
    (state_bounds G S (by decide : 0 < 2) regular independent evenOrder).2.2
  have residCard : ((residual G S).card : ℤ) = surplus G S + 2 := by
    rw [surplus, slotTwo]
    omega
  have residLe : ((residual G S).card : ℤ) ≤ 4 := by omega
  have degLedger : ((∑ v ∈ residual G S, residualDegree G S v : ℕ) : ℤ) =
      4 * surplus G S + 2 * internalEdgeCount G (boundary G S) := by
    simpa using residual_degree_identity G S regular independent evenOrder
  have pairLedger : 2 * (extensionCount G S 2 : ℤ) +
      ((∑ v ∈ residual G S, residualDegree G S v : ℕ) : ℤ) + (residual G S).card =
      ((residual G S).card : ℤ) * (residual G S).card := by
    exact_mod_cast two_extension_ledger G S
  have timesSurplus :
      ((residual G S).card : ℤ) * surplus G S ≤ 4 * surplus G S :=
    mul_le_mul_of_nonneg_right residLe nonnegative
  have square :
      ((residual G S).card : ℤ) * (residual G S).card =
        ((residual G S).card : ℤ) * surplus G S + 2 * (residual G S).card := by
    calc
      _ = ((residual G S).card : ℤ) * (surplus G S + 2) :=
        congrArg (fun r : ℤ => ((residual G S).card : ℤ) * r) residCard
      _ = _ := by ring
  have doubleGap : 2 * (extensionCount G S 2 : ℤ) + 2 * (internalEdgeCount G (boundary G S) : ℤ) ≤
      (residual G S).card := by
    linarith only [degLedger, pairLedger, timesSurplus, square]
  have doubleGapQ : 2 * (extensionCount G S 2 : ℚ) + 2 * (internalEdgeCount G (boundary G S) : ℚ) ≤
      (residual G S).card := by exact_mod_cast doubleGap
  have residCardQ : ((residual G S).card : ℚ) = (surplus G S : ℚ) + 2 := by
    exact_mod_cast residCard
  have envelopeCoeff : (envelope 2 2 (surplus G S)).coeff 2 = ((residual G S).card : ℚ) / 2 := by
    rw [envelope_base_coeff (d := 2) (t := 2) (by decide) (by decide) (surplus G S) surplusLe, residCardQ]
    norm_num
    ring
  rw [envelopeCoeff]
  linarith only [doubleGapQ]

/-- Strictness at the exceptional local leaf, for use by the ancestor
transport in the d=2, M=4 case of R549. -/
theorem exceptional_two_slot_strict (S : Finset V)
    (regular : G.IsRegularOfDegree 2) (independent : G.IsIndepSet (S : Set V))
    (evenOrder : 2 ∣ Fintype.card V) (slotTwo : slots S = 2)
    (nonnegative : 0 ≤ surplus G S) (boundaryPositive : 0 < internalEdgeCount G (boundary G S)) :
    (extensionCount G S 2 : ℚ) < (envelope 2 2 (surplus G S)).coeff 2 := by
  have positiveQ : (0 : ℚ) < internalEdgeCount G (boundary G S) := by exact_mod_cast boundaryPositive
  exact (lt_add_of_pos_right _ positiveQ).trans_le
    (exceptional_two_slot_gap G S regular independent evenOrder slotTwo nonnegative)

end KiwiLean.R549
