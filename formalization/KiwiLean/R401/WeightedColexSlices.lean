module

public import KiwiLean.R401.ColexMacaulay

@[expose] public section

/-!
# R401 §5: weighted slices of the actual colex list

A term of weight l is obtained by taking a degree-l monomial on the
non-y alphabet, shifting every letter by one, and filling the
remaining slots with y. This section checks the exact bijection and
the order comparisons with the largest factors of a cutoff term.

For a low weight l ≤ m, membership before the cutoff is equivalent
to membership in the l-shadow of the initial m-blocks. For weight
l ≥ m the m largest factors are precisely the m largest non-y
factors, interpreted in the shifted alphabet.
-/

namespace KiwiLean.R401.WeightedColexSlices

open ColexShadow Monomial

noncomputable section

variable {v l m D : ℕ}

/-- Include a monomial on the non-y alphabet into the larger alphabet,
where y is inserted as the smallest letter. -/
def shiftLetters (w : Monomial v l) : Monomial (v+1) l :=
  ⟨toLex (fun i => (w.factor i).succ), fun _ _ hij =>
    Fin.succ_le_succ_iff.mpr (w.factor_antitone hij)⟩

@[simp] theorem factor_shiftLetters (w : Monomial v l) (i : Fin l) :
    (shiftLetters w).factor i = (w.factor i).succ := rfl

theorem shiftLetters_strictMono : StrictMono (@shiftLetters v l) := by
  intro a b hab
  obtain ⟨i,before,here⟩ := lt_iff_first_difference.mp hab
  exact lt_iff_first_difference.mpr
    ⟨i,fun j hj => congrArg Fin.succ (before j hj),Fin.succ_lt_succ_iff.mpr here⟩

theorem shiftLetters_le_iff {a b : Monomial v l} : shiftLetters a ≤ shiftLetters b ↔ a ≤ b :=
  shiftLetters_strictMono.le_iff_le

theorem shiftLetters_lt_iff {a b : Monomial v l} : shiftLetters a < shiftLetters b ↔ a < b :=
  shiftLetters_strictMono.lt_iff_lt

/-- Insert y to fill a monomial of weight l out to degree D. -/
def weightTerm (lD : l ≤ D) (w : Monomial v l) : Monomial (v+1) D :=
  padLeast lD (shiftLetters w)

theorem weightTerm_largestFactors (ml : m ≤ l) (lD : l ≤ D) (w : Monomial v l) :
    largestFactors (ml.trans lD) (weightTerm lD w) = shiftLetters (largestFactors ml w) := by
  apply Monomial.ext
  intro i
  rw [factor_largestFactors, weightTerm, padLeast,
    factor_pad_below _ _ _ _ (Fin.castLE (ml.trans lD) i) (i.isLt.trans_le ml)]
  rfl

theorem weightTerm_weight (lD : l ≤ D) (w : Monomial v l) : (weightTerm lD w).weight = l := by
  have upper := weight_padLeast_le lD (shiftLetters w)
  change (weightTerm lD w).weight ≤ l at upper
  refine le_antisymm upper ?_
  by_contra! short
  let j : Fin D := ⟨(weightTerm lD w).weight, short.trans_le lD⟩
  have zero := (weight_le_iff_tail_zero (upper.trans lD) (weightTerm lD w)).mp le_rfl j le_rfl
  rw [weightTerm, padLeast, factor_pad_below _ _ _ _ j short, factor_shiftLetters] at zero
  exact Fin.succ_ne_zero _ zero

/-- An index below the weight visibly records a non-y factor. -/
theorem factor_ne_zero_of_lt_weight {w : Monomial (v+1) D} {i : Fin D} (hi : i.val < w.weight) :
    w.factor i ≠ 0 := by
  intro h
  have tailZero : ∀ j : Fin D, i.val ≤ j.val → w.factor j = 0 := by
    intro j hij
    apply le_antisymm _ (Fin.zero_le _)
    rw [← h]
    exact w.factor_antitone hij
  have bound := (weight_le_iff_tail_zero i.isLt.le w).mpr tailZero
  omega

/-- Read the l largest non-y factors in the non-y alphabet. -/
def unshiftTop (lD : l ≤ D) (w : Monomial (v+1) D) (enough : l ≤ w.weight) : Monomial v l :=
  ⟨toLex (fun i => (w.factor (Fin.castLE lD i)).pred
    (factor_ne_zero_of_lt_weight (i.isLt.trans_le enough))), by
    intro i j hij
    apply Fin.succ_le_succ_iff.mp
    change ((w.factor (Fin.castLE lD j)).pred (factor_ne_zero_of_lt_weight (j.isLt.trans_le enough))).succ ≤
      ((w.factor (Fin.castLE lD i)).pred (factor_ne_zero_of_lt_weight (i.isLt.trans_le enough))).succ
    rw [Fin.succ_pred, Fin.succ_pred]
    exact w.factor_antitone (show Fin.castLE lD i ≤ Fin.castLE lD j from hij)⟩

theorem shiftLetters_unshiftTop (lD : l ≤ D) (w : Monomial (v+1) D) (enough : l ≤ w.weight) :
    shiftLetters (unshiftTop lD w enough) = largestFactors lD w := by
  apply Monomial.ext
  intro i
  rw [factor_shiftLetters, factor_largestFactors]
  change ((w.factor (Fin.castLE lD i)).pred
    (factor_ne_zero_of_lt_weight (w := w) (i := Fin.castLE lD i) (i.isLt.trans_le enough))).succ = _
  exact Fin.succ_pred _ _

theorem largestFactors_unshiftTop (lm : l ≤ m) (mD : m ≤ D) (w : Monomial (v+1) D)
    (enough : m ≤ w.weight) :
    largestFactors lm (unshiftTop mD w enough) =
      unshiftTop (lm.trans mD) w (lm.trans enough) := by
  apply Monomial.ext
  intro i
  rfl

theorem weightTerm_unshiftTop (lD : l ≤ D) (w : Monomial (v+1) D) (exactWeight : w.weight = l) :
    weightTerm lD (unshiftTop lD w exactWeight.ge) = w := by
  rw [weightTerm, shiftLetters_unshiftTop]
  exact (padLargest_eq_iff_weight_le lD w).2 exactWeight.le

theorem unshiftTop_weightTerm (lD : l ≤ D) (w : Monomial v l) :
    unshiftTop lD (weightTerm lD w) (weightTerm_weight lD w).ge = w := by
  apply shiftLetters_strictMono.injective
  rw [shiftLetters_unshiftTop, weightTerm, largestFactors_padLeast]

/-- An exact equivalence of all terms in a weight stratum with the
ordinary prescribed-degree colex monomials on the non-y letters. -/
def weightEquiv (v : ℕ) (lD : l ≤ D) :
    Monomial v l ≃ {w : Monomial (v+1) D // w.weight = l} where
  toFun w := ⟨weightTerm lD w, weightTerm_weight lD w⟩
  invFun w := unshiftTop lD w.val w.property.ge
  left_inv := unshiftTop_weightTerm lD
  right_inv w := Subtype.ext (weightTerm_unshiftTop lD w.val w.property)

/-- The true initial-segment condition at low weight. The y-padded
degree-l monomial lies before the full cutoff exactly when its
unshifted form is in the degree-l shadow of the cutoff's top-m prefix. -/
theorem low_weight_le_iff_shadow (lm : l ≤ m) (mD : m ≤ D)
    (cutoff : Monomial (v+1) D) (enough : m ≤ cutoff.weight) (w : Monomial v l) :
    weightTerm (lm.trans mD) w ≤ cutoff ↔
      w ∈ lowerShadow l (Set.Iic (unshiftTop mD cutoff enough)) := by
  rw [weightTerm, padLeast_le_iff, ← shiftLetters_unshiftTop _ cutoff (lm.trans enough),
    shiftLetters_le_iff]
  rw [lowerShadow_Iic lm, Set.mem_Iic, largestFactors_unshiftTop]

/-- At a high weight l, testing an m-block amounts to testing the
ordinary largest divisor on degree-l monomials without y. -/
theorem high_weight_largest_lt_iff (ml : m ≤ l) (lD : l ≤ D)
    (cutoff : Monomial v m) (w : Monomial v l) :
    largestFactors (ml.trans lD) (weightTerm lD w) < shiftLetters cutoff ↔
      largestFactors ml w < cutoff := by
  rw [weightTerm_largestFactors, shiftLetters_lt_iff]

end

end KiwiLean.R401.WeightedColexSlices
