import KiwiLean.R209.AuxiliaryLossBudget

/-!
# R209: finite auxiliary-word existence by positive prefix growth

The forbidden-witness losses in each extension are smaller than the
available one-letter extensions. The proof is purely a finite count,
not the deterministic polynomial-time algorithm in §3.
-/

namespace KiwiLean.R209

noncomputable def auxRealCount (p n : ℕ) : ℝ := (auxGoodWords p (p ^ 32) n).card

noncomputable def auxGrowthFactor (p : ℕ) : ℝ := (p : ℝ) ^ 32 * auxBeta p

private theorem auxGrowthFactor_pos {p : ℕ} (hp : 2 ≤ p) : 0 < auxGrowthFactor p := by
  have pp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  exact mul_pos (pow_pos pp _) (auxBeta_pos hp)

/-- Recover the integer suffix bound from its normalized weight. -/
private theorem auxGrowthFactor_pow_mul_loss {p m : ℕ} (hp : 2 ≤ p) (positive : 0 < m) :
    auxGrowthFactor p ^ (m - 1) * ((p : ℝ) ^ 32 * auxLossWeight p m) =
      (m : ℝ) * (m.choose (auxWitnessSize p m) : ℝ) ^ 2 *
        ((p : ℝ) ^ 32) ^ (m - auxWitnessSize p m) := by
  let Q : ℝ := (p : ℝ) ^ 32
  let B := auxBeta p
  let h := auxWitnessSize p m
  have pp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have qNonzero : Q ≠ 0 := (pow_pos pp _).ne'
  have bNonzero : B ≠ 0 := (auxBeta_pos hp).ne'
  have hLe : h ≤ m := auxWitnessSize_le_length positive
  have exponent : m - h + h = (m - 1) + 1 := by omega
  have combine : Q ^ (m - h) * Q ^ h = Q ^ (m - 1) * Q := by
    rw [← pow_add, exponent, pow_succ]
  have qCancel : Q ^ (m - 1) * Q * (Q ^ h)⁻¹ = Q ^ (m - h) := by
    rw [← combine, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ qNonzero), mul_one]
  have bCancel : B ^ (m - 1) * (B ^ (m - 1))⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero _ bNonzero)
  change (Q * B) ^ (m - 1) * (Q * ((m : ℝ) * (m.choose h : ℝ) ^ 2 * Q⁻¹ ^ h * B⁻¹ ^ (m - 1))) =
    (m : ℝ) * (m.choose h : ℝ) ^ 2 * Q ^ (m - h)
  rw [mul_pow, inv_pow, inv_pow]
  calc
    _ = ((m : ℝ) * (m.choose h : ℝ) ^ 2) * (Q ^ (m - 1) * Q * (Q ^ h)⁻¹) *
          (B ^ (m - 1) * (B ^ (m - 1))⁻¹) := by ring
    _ = _ := by rw [qCancel, bCancel, mul_one]

/-- Iterating established one-step growth gives control of any earlier
prefix count relative to the count immediately before extension. -/
private theorem aux_growth_iterate {p n : ℕ} (hp : 2 ≤ p)
    (previous : ∀ k < n, auxGrowthFactor p * auxRealCount p k ≤ auxRealCount p (k + 1))
    (start gap : ℕ) (within : start + gap ≤ n) :
    auxGrowthFactor p ^ gap * auxRealCount p start ≤ auxRealCount p (start + gap) := by
  induction gap with
  | zero => simp
  | succ gap ih =>
      have before : start + gap < n := by omega
      calc
        _ = auxGrowthFactor p * (auxGrowthFactor p ^ gap * auxRealCount p start) := by rw [pow_succ]; ring
        _ ≤ auxGrowthFactor p * auxRealCount p (start + gap) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) (auxGrowthFactor_pos hp).le
        _ ≤ _ := previous (start + gap) before

/-- Good words grow by at least q*beta at each extension, uniformly in
the length. This is a real-valued comparison of natural finite counts. -/
theorem auxGoodWords_growth {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    auxGrowthFactor p * auxRealCount p n ≤ auxRealCount p (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n previous =>
      let Q : ℝ := (p : ℝ) ^ 32
      let term (i : Fin n) : ℝ :=
        let m := i.val + 2
        auxRealCount p (n + 1 - m) * ((m : ℝ) * (m.choose (auxWitnessSize p m) : ℝ) ^ 2 *
          Q ^ (m - auxWitnessSize p m))
      have recurrence : auxRealCount p n * Q ≤ auxRealCount p (n + 1) + ∑ i : Fin n, term i := by
        have castRec := (Nat.cast_le (α := ℝ)).2 (auxGoodWords_count_recurrence p (p ^ 32) n)
        push_cast at castRec
        simpa only [auxRealCount, Q, term, Nat.cast_add, Nat.cast_ofNat] using castRec
      have qNonneg : 0 ≤ Q := by dsimp [Q]; positivity
      have countNonneg : 0 ≤ auxRealCount p n := by unfold auxRealCount; positivity
      have termBound (i : Fin n) : term i ≤ auxRealCount p n * (Q * auxLossWeight p (i.val + 2)) := by
        let m := i.val + 2
        let start := n + 1 - m
        have mPos : 0 < m := by dsimp [m]; omega
        have endEq : start + (m - 1) = n := by
          have := i.isLt
          dsimp [start, m]
          omega
        have through := aux_growth_iterate hp previous start (m - 1) endEq.le
        have previousBound : auxGrowthFactor p ^ (m - 1) * auxRealCount p start ≤ auxRealCount p n :=
          through.trans_eq (congrArg (auxRealCount p) endEq)
        calc
          term i = (auxGrowthFactor p ^ (m - 1) * auxRealCount p start) * (Q * auxLossWeight p m) := by
            change auxRealCount p start * ((m : ℝ) * (m.choose (auxWitnessSize p m) : ℝ) ^ 2 *
                Q ^ (m - auxWitnessSize p m)) = _
            rw [← auxGrowthFactor_pow_mul_loss hp mPos]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_right previousBound
            (mul_nonneg qNonneg (auxLossWeight_nonneg hp m))
      have losses : ∑ i : Fin n, term i ≤ auxRealCount p n * (Q * (1 / (p : ℝ) ^ 2)) := by
        calc
          _ ≤ ∑ i : Fin n, auxRealCount p n * (Q * auxLossWeight p (i.val + 2)) :=
            Finset.sum_le_sum (fun i _ => termBound i)
          _ = auxRealCount p n * (Q * ∑ i : Fin n, auxLossWeight p (i.val + 2)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (auxLossWeight_sum_le hp n) qNonneg) countNonneg
      have decompose : auxGrowthFactor p * auxRealCount p n =
          auxRealCount p n * Q - auxRealCount p n * (Q * (1 / (p : ℝ) ^ 2)) := by
        unfold auxGrowthFactor auxBeta Q
        ring
      rw [decompose]
      linarith only [recurrence, losses]

/-- Auxiliary existence on exactly the original alphabet size at every
finite length, without asserting an efficient search algorithm. -/
theorem exists_auxGood_word {p : ℕ} (hp : 2 ≤ p) (N : ℕ) :
    ∃ word : AuxWord (p ^ 32) N, AuxGood p word := by
  have positive : ∀ n, 0 < auxRealCount p n := by
    intro n
    induction n with
    | zero =>
        unfold auxRealCount
        rw [auxGoodWords_card_zero]
        norm_num
    | succ n ih =>
        exact (mul_pos (auxGrowthFactor_pos hp) ih).trans_le (auxGoodWords_growth hp n)
  have countPositive : 0 < (auxGoodWords p (p ^ 32) N).card := by
    have h := positive N
    unfold auxRealCount at h
    exact_mod_cast h
  obtain ⟨word, wordGood⟩ := Finset.card_pos.1 countPositive
  exact ⟨word, mem_auxGoodWords.1 wordGood⟩

end KiwiLean.R209
