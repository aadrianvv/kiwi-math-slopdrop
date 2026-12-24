import KiwiLean.R549.UpperBound
import KiwiLean.R549.EnvelopeStrict
import KiwiLean.R549.ResidualPolynomial

/-!
# Exposure transports the coefficient deficit

The weighted chord spends the actual residual degree mass, including the
boundary's internal edges. This is the one-step graph inequality in RIGIDITY.md.
-/

open scoped BigOperators Polynomial
open Finset Polynomial

namespace KiwiLean.R549

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Difference between the envelope and the actual residual polynomial. -/
noncomputable def residualDeficit (d m : ℕ) (S : Finset V) : RatPoly :=
  envelope d m (surplus G S) - residualIndependencePolynomial G S

/-- The extra normalized chord mass from edges internal to the boundary. -/
def residualExcess (d : ℕ) (S : Finset V) : ℚ :=
  2 * (internalEdgeCount G (boundary G S) : ℚ) / d

private theorem residual_card_eq_slot_add_surplus (S : Finset V) {m : ℕ}
    (slotValue : slots S = (m : ℤ)) :
    ((residual G S).card : ℚ) = (m : ℚ) + (surplus G S : ℚ) := by
  have intLedger : ((residual G S).card : ℤ) = (m : ℤ) + surplus G S := by
    unfold surplus
    rw [slotValue]
    omega
  exact_mod_cast intLedger

theorem residualDeficit_nonneg (S : Finset V) {d m : ℕ}
    (positive : 0 < d) (regular : G.IsRegularOfDegree d)
    (independent : G.IsIndepSet (S : Set V)) (evenOrder : 2 ∣ Fintype.card V)
    (slotValue : slots S = (m : ℤ)) (enoughSlots : d ≤ m) (inDomain : -(d : ℤ) ≤ surplus G S) :
    CoeffNonneg (residualDeficit G d m S) := by
  intro t
  rw [residualDeficit, Polynomial.coeff_sub, residualIndependencePolynomial_coeff]
  exact sub_nonneg.2 (extensionCount_le_envelope G S positive regular independent evenOrder
    slotValue enoughSlots inDomain (concreteEnvelopeFacts positive) t)

/-- The exact normalized mass, not just its lower bound `2x`. -/
theorem sum_normalized_residual_degrees (S : Finset V) {d : ℕ}
    (positive : 0 < d) (regular : G.IsRegularOfDegree d)
    (independent : G.IsIndepSet (S : Set V)) (evenOrder : 2 ∣ Fintype.card V) :
    (∑ v ∈ residual G S, (residualDegree G S v : ℚ) / d) =
      2 * (surplus G S : ℚ) + residualExcess G d S := by
  have degreeLedger : (∑ v ∈ residual G S, (residualDegree G S v : ℚ)) =
      2 * (d : ℚ) * (surplus G S : ℚ) + 2 * (internalEdgeCount G (boundary G S) : ℚ) := by
    exact_mod_cast residual_degree_identity G S regular independent evenOrder
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast positive.ne'
  rw [← Finset.sum_div, degreeLedger, residualExcess, add_div]
  congr 1
  field_simp [hdQ]

private theorem weighted_envelope_child_sum (S : Finset V) {d m : ℕ}
    (positive : 0 < d) (regular : G.IsRegularOfDegree d)
    (independent : G.IsIndepSet (S : Set V)) (evenOrder : 2 ∣ Fintype.card V)
    (slotValue : slots S = (m : ℤ)) (large : d < m) :
    CoeffLE (∑ v ∈ residual G S, envelope d (m - 1) (surplus G (insert v S)))
      (((m : ℚ) - (surplus G S : ℚ) - residualExcess G d S) • envelope d (m - 1) (surplus G S) +
       (2 * (surplus G S : ℚ) + residualExcess G d S) •
        envelope d (m - 1) (surplus G S - (d : ℤ))) := by
  intro t
  let R := residual G S
  let x := surplus G S
  let e := residualExcess G d S
  let lo := (envelope d (m - 1) (x - (d : ℤ))).coeff t
  let hi := (envelope d (m - 1) x).coeff t
  let value := fun v => (envelope d (m - 1) (surplus G (insert v S))).coeff t
  let weight := fun v => (residualDegree G S v : ℚ) / d
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_add, Polynomial.coeff_smul, smul_eq_mul]
  change (∑ v ∈ R, value v) ≤ ((m : ℚ) - (x : ℚ) - e) * hi + (2 * (x : ℚ) + e) * lo
  have size : (R.card : ℚ) = m + (x : ℚ) := residual_card_eq_slot_add_surplus G S slotValue
  have mass : (∑ v ∈ R, weight v) = 2 * (x : ℚ) + e :=
    sum_normalized_residual_degrees G S positive regular independent evenOrder
  have childLarge : d ≤ m - 1 := by omega
  by_cases endpoint : x = (m : ℤ)
  · have dQ : (d : ℚ) ≠ 0 := by exact_mod_cast positive.ne'
    have xQ : (x : ℚ) = m := by exact_mod_cast endpoint
    have degrees : ∀ v ∈ R, residualDegree G S v = d := fun v hv =>
      residualDegree_eq_at_right_endpoint G S regular independent evenOrder
        (endpoint.trans slotValue.symm) hv
    have massAtEnd : (∑ v ∈ R, weight v) = R.card := by
      calc
        (∑ v ∈ R, weight v) = ∑ _v ∈ R, (1 : ℚ) := by
          apply Finset.sum_congr rfl
          intro v hv
          simp [weight, degrees v hv, dQ]
        _ = _ := by simp
    have noExcess : e = 0 := by linarith only [mass, massAtEnd, size, xQ]
    have allAtLower : ∀ v ∈ R, value v = lo := by
      intro v hv
      have child := surplus_insert G S hv
      rw [degrees v hv] at child
      simp only [value, lo, x, child]
    apply le_of_eq
    calc
      (∑ v ∈ R, value v) = ∑ _v ∈ R, lo := Finset.sum_congr rfl allAtLower
      _ = (R.card : ℚ) * lo := by simp
      _ = ((m : ℚ) - (x : ℚ) - e) * hi + (2 * (x : ℚ) + e) * lo := by
        rw [size, xQ, noExcess]
        ring
  · have hiLo : lo ≤ hi :=
      envelope_mono (a := x - (d : ℤ)) (b := x) positive childLarge (by omega) t
    have chords : ∀ v ∈ R, value v ≤ (1 - weight v) * hi + weight v * lo := by
      intro v hv
      let ell := residualDegree G S v
      have ellLower : (0 : ℤ) ≤ ell := by positivity
      have ellUpper : (ell : ℤ) ≤ (d : ℤ) := by exact_mod_cast residualDegree_le G S regular v
      have child : surplus G (insert v S) = x - (ell : ℤ) := surplus_insert G S hv
      have chord := chordEnvelope positive childLarge x (ell : ℤ) ellLower ellUpper t
      simpa only [value, weight, hi, lo, ell, child, Int.cast_natCast, Polynomial.coeff_add,
        Polynomial.coeff_smul, smul_eq_mul] using chord
    calc
      (∑ v ∈ R, value v) ≤
          ((R.card : ℚ) - (2 * (x : ℚ) + e)) * hi + (2 * (x : ℚ) + e) * lo :=
        sum_chord_le_of_lower_mass R value weight lo hi _ hiLo chords mass.ge
      _ = ((m : ℚ) - (x : ℚ) - e) * hi + (2 * (x : ℚ) + e) * lo := by
        rw [size]
        ring

/-- The actual graph defect inequality (D'_S) dominates the sum of child
defects plus the boundary-edge contribution. No equality assumptions on the graph. -/
theorem derivative_residualDeficit_exposure (S : Finset V) {d m : ℕ}
    (positive : 0 < d) (regular : G.IsRegularOfDegree d)
    (independent : G.IsIndepSet (S : Set V)) (evenOrder : 2 ∣ Fintype.card V)
    (slotValue : slots S = (m : ℤ)) (large : d < m) (nonnegative : 0 ≤ surplus G S) :
    CoeffLE
      ((∑ v ∈ residual G S, residualDeficit G d (m - 1) (insert v S)) +
        residualExcess G d S • jump d (m - 1) 1)
      (derivative (residualDeficit G d m S)) := by
  have right : surplus G S ≤ (m : ℤ) :=
    (state_bounds G S positive regular independent evenOrder).2.2.trans_eq slotValue
  have weighted := weighted_envelope_child_sum G S positive regular independent evenOrder
    slotValue large
  have eNonneg : 0 ≤ residualExcess G d S := by unfold residualExcess; positivity
  have numeric := derivative_deficit_retain_excess
    (F := residualIndependencePolynomial G S) positive large nonnegative right eNonneg weighted
  rw [derivative_residualIndependencePolynomial, ← Finset.sum_sub_distrib] at numeric
  exact numeric

/-- The child's actual slot count and left domain edge. -/
theorem child_exposure_data (S : Finset V) {d m : ℕ} (regular : G.IsRegularOfDegree d)
    (independent : G.IsIndepSet (S : Set V)) (slotValue : slots S = (m : ℤ))
    (presentSlots : 0 < m) (nonnegative : 0 ≤ surplus G S) {v : V} (hv : v ∈ residual G S) :
    G.IsIndepSet ((insert v S : Finset V) : Set V) ∧
      slots (insert v S) = (↑(m - 1 : ℕ) : ℤ) ∧ -(d : ℤ) ≤ surplus G (insert v S) := by
  refine ⟨independent_insert_of_mem_residual G independent hv, ?_, ?_⟩
  · rw [slots_insert S ((mem_residual G).1 hv).1, slotValue]
    omega
  · have degreeBound : (residualDegree G S v : ℤ) ≤ (d : ℤ) := by
      exact_mod_cast residualDegree_le G S regular v
    rw [surplus_insert G S hv]
    omega


private theorem child_deficits_nonneg (S : Finset V) {d m : ℕ}
    (positive : 0 < d) (regular : G.IsRegularOfDegree d)
    (independent : G.IsIndepSet (S : Set V)) (evenOrder : 2 ∣ Fintype.card V)
    (slotValue : slots S = (m : ℤ)) (large : d < m) (nonnegative : 0 ≤ surplus G S)
    {v : V} (hv : v ∈ residual G S) :
    CoeffNonneg (residualDeficit G d (m - 1) (insert v S)) := by
  obtain ⟨childIndep, childSlots, childFloor⟩ := child_exposure_data G S regular independent
    slotValue (by omega) nonnegative hv
  exact residualDeficit_nonneg G _ positive regular childIndep evenOrder childSlots
    (by omega) childFloor

private theorem parent_strict_of_derivative_deficit_pos (S : Finset V) {d m k : ℕ}
    (derivativePositive : 0 < (derivative (residualDeficit G d m S)).coeff k) :
    (extensionCount G S (k + 1) : ℚ) < (envelope d m (surplus G S)).coeff (k + 1) := by
  rw [Polynomial.coeff_derivative, residualDeficit, Polynomial.coeff_sub,
    residualIndependencePolynomial_coeff] at derivativePositive
  exact sub_pos.1 (pos_of_mul_pos_left derivativePositive (by positivity))

/-- If the exposed state's boundary has an internal edge, its own deficit
is strict at every coefficient from 2 through the current slot count. -/
theorem residual_count_strict_of_boundary_edge (S : Finset V) {d m k : ℕ}
    (positive : 0 < d) (regular : G.IsRegularOfDegree d)
    (independent : G.IsIndepSet (S : Set V)) (evenOrder : 2 ∣ Fintype.card V)
    (slotValue : slots S = (m : ℤ)) (large : d < m) (nonnegative : 0 ≤ surplus G S)
    (boundaryPositive : 0 < internalEdgeCount G (boundary G S)) (hk : 0 < k) (hmk : k ≤ m - 1) :
    (extensionCount G S (k + 1) : ℚ) < (envelope d m (surplus G S)).coeff (k + 1) := by
  apply parent_strict_of_derivative_deficit_pos G S
  have inequality := derivative_residualDeficit_exposure G S positive regular independent evenOrder
    slotValue large nonnegative k
  rw [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul] at inequality
  have sumNonneg : 0 ≤ ∑ v ∈ residual G S, (residualDeficit G d (m - 1) (insert v S)).coeff k :=
    Finset.sum_nonneg fun v hv => child_deficits_nonneg G S positive regular independent evenOrder
      slotValue large nonnegative hv k
  have eQ : (0 : ℚ) < internalEdgeCount G (boundary G S) := by exact_mod_cast boundaryPositive
  have ePos : 0 < residualExcess G d S := by unfold residualExcess; positivity
  have jumpPos := first_jump_coeff_pos (m := m - 1) positive (by omega) hk hmk
  exact (add_pos_of_nonneg_of_pos sumNonneg (mul_pos ePos jumpPos)).trans_le inequality

/-- A strict child coefficient propagates one degree higher at the parent.
All the other children and the boundary-error term are nonnegative. -/
theorem residual_count_strict_of_child (S : Finset V) {d m k : ℕ}
    (positive : 0 < d) (regular : G.IsRegularOfDegree d)
    (independent : G.IsIndepSet (S : Set V)) (evenOrder : 2 ∣ Fintype.card V)
    (slotValue : slots S = (m : ℤ)) (large : d < m) (nonnegative : 0 ≤ surplus G S)
    {v : V} (hv : v ∈ residual G S)
    (childStrict : (extensionCount G (insert v S) k : ℚ) <
      (envelope d (m - 1) (surplus G (insert v S))).coeff k) :
    (extensionCount G S (k + 1) : ℚ) < (envelope d m (surplus G S)).coeff (k + 1) := by
  apply parent_strict_of_derivative_deficit_pos G S
  let value := fun w => (residualDeficit G d (m - 1) (insert w S)).coeff k
  have allNonneg : ∀ w ∈ residual G S, 0 ≤ value w := fun w hw =>
    child_deficits_nonneg G S positive regular independent evenOrder slotValue large nonnegative hw k
  have childPos : 0 < value v := by
    simpa only [value, residualDeficit, Polynomial.coeff_sub,
      residualIndependencePolynomial_coeff, sub_pos] using childStrict
  have sumPos : 0 < ∑ w ∈ residual G S, value w :=
    childPos.trans_le (Finset.single_le_sum allNonneg hv)
  have inequality := derivative_residualDeficit_exposure G S positive regular independent evenOrder
    slotValue large nonnegative k
  rw [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul] at inequality
  have eNonneg : 0 ≤ residualExcess G d S := by unfold residualExcess; positivity
  have jumpNonneg : 0 ≤ (jump d (m - 1) 1).coeff k :=
    jump_coeffNonneg (by simpa using (by omega : d ≤ m - 1)) k
  exact (add_pos_of_pos_of_nonneg sumPos (mul_nonneg eNonneg jumpNonneg)).trans_le inequality

end KiwiLean.R549
