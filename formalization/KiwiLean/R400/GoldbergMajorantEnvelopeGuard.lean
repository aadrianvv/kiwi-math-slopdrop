import KiwiLean.R400.GoldbergMajorantEnvelopeRows
import KiwiLean.R400.GoldbergMajorantEnvelopeReadout

/-!
# Original shift-cell guard, uniformly in its index

Pair positive and negative initial coefficients before bounding their mass:
their combined numerator depends on the width, not the cell's position.
The two actual ceiling roundings each cost less than one integer unit.
-/
set_option autoImplicit false

namespace KiwiLean.R400.MajorantEnvelope

open Finset

private theorem listRangeSum {A : Type} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem shiftBounds {k : ℕ} (hk : k < 65) :
    -323 ≤ shiftLower k ∧ shiftLower k ≤ shiftUpper k ∧ shiftUpper k ≤ 323 ∧
      shiftUpper k - shiftLower k ≤ 10 := by
  have ki : (k : ℤ) < 65 := by exact_mod_cast hk
  have kn : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  unfold shiftUpper shiftLower
  omega

private theorem scaledCeil_le_add_one {x : ℚ} (hx : 0 ≤ x) :
    (scaledCeil x : ℚ) ≤ (majorantScale : ℚ) * x + 1 := by
  let y : ℚ := (majorantScale : ℚ) * x
  have yn : 0 ≤ y := mul_nonneg (Nat.cast_nonneg _) hx
  have hn : 0 ≤ y.ceil := by exact_mod_cast yn.trans Rat.le_ceil
  have eq : (y.ceil.toNat : ℚ) = (y.ceil : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hn
  have h : ((y.ceil - 1 : ℤ) : ℚ) < y :=
    Rat.lt_ceil_iff.mp (by omega)
  push_cast at h
  change (y.ceil.toNat : ℚ) ≤ y + 1
  rw [eq]
  linarith

private theorem coefficient_nonneg {lo hi : ℤ} (low : -323 ≤ lo) (ord : lo ≤ hi)
    (high : hi ≤ 323) (n : ℕ) (negative : Bool) :
    0 ≤ initialCoefficientCap lo hi n negative := by
  have hn : (0 : ℚ) ≤ majorantRatio := by norm_num [majorantRatio]
  have hd : 0 ≤ 1 - majorantRatio ^ (4 * n) :=
    sub_nonneg.mpr (pow_le_one₀ hn (by norm_num [majorantRatio]))
  have numA : (0 : ℚ) ≤ ((323 - lo : ℤ) : ℚ) := by exact_mod_cast (show 0 ≤ 323 - lo by omega)
  have numB : (0 : ℚ) ≤ ((323 + hi : ℤ) : ℚ) := by exact_mod_cast (show 0 ≤ 323 + hi by omega)
  cases negative <;> simp only [initialCoefficientCap, Bool.false_eq_true, ↓reduceIte] <;> positivity

set_option maxHeartbeats 1000000 in
/-- Convenient geometric cap for the *pair*, before ceilings. -/
theorem initialCoefficientPair_le {lo hi : ℤ} (width : hi - lo ≤ 10) {n : ℕ} (hn : 0 < n) :
    initialCoefficientCap lo hi n false + initialCoefficientCap lo hi n true ≤
      (27 / 20 : ℚ) * majorantRatio ^ n := by
  have rn : (0 : ℚ) ≤ majorantRatio := by norm_num [majorantRatio]
  have rone : majorantRatio ≤ 1 := by norm_num [majorantRatio]
  have hnum : majorantRatio ^ (2 * n) ≤ majorantRatio ^ 2 :=
    pow_le_pow_of_le_one rn rone (by omega)
  have hden : majorantRatio ^ (4 * n) ≤ majorantRatio ^ 4 :=
    pow_le_pow_of_le_one rn rone (by omega)
  have denPos : 0 < 1000 * (1 - majorantRatio ^ (4 * n)) := by
    have h : majorantRatio ^ 4 < 1 := by norm_num [majorantRatio]
    exact mul_pos (by norm_num) (sub_pos.mpr (hden.trans_lt h))
  have hwidth : (646 : ℚ) + (hi : ℚ) - (lo : ℚ) ≤ 656 := by
    have h : (hi : ℚ) - (lo : ℚ) ≤ 10 := by exact_mod_cast width
    linarith
  have eq :
      initialCoefficientCap lo hi n false + initialCoefficientCap lo hi n true =
        (2 * (646 + (hi : ℚ) - (lo : ℚ)) * (1 + majorantRatio ^ (2 * n)) *
          majorantRatio ^ n) / (1000 * (1 - majorantRatio ^ (4 * n))) := by
    simp only [initialCoefficientCap, Bool.false_eq_true, ↓reduceIte]
    rw [← add_div]
    apply congrArg (fun a : ℚ => a / (1000 * (1 - majorantRatio ^ (4 * n))))
    push_cast
    ring
  rw [eq, div_le_iff₀ denPos]
  have mid : 2 * (646 + (hi : ℚ) - (lo : ℚ)) * (1 + majorantRatio ^ (2 * n)) ≤
      (27 / 20 : ℚ) * (1000 * (1 - majorantRatio ^ (4 * n))) := calc
    _ ≤ 2 * 656 * (1 + majorantRatio ^ (2 * n)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwidth (by norm_num)) (by positivity)
    _ ≤ 2 * 656 * (1 + majorantRatio ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hnum) (by norm_num)
    _ ≤ (27 / 20 : ℚ) * (1000 * (1 - majorantRatio ^ 4)) := by norm_num [majorantRatio]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hden _) (by norm_num)) (by norm_num)
  calc
    _ ≤ (27 / 20 : ℚ) * (1000 * (1 - majorantRatio ^ (4 * n))) * majorantRatio ^ n :=
      mul_le_mul_of_nonneg_right mid (pow_nonneg rn _)
    _ = _ := by ring

private theorem sumInitialCharge (caps : ℕ → Bool → ℚ) (n : ℕ) (negative : Bool) :
    (∑ r : Fin 20, initialSlotCharge caps n negative r) = scaledCeil (caps n negative) := by
  rw [Finset.sum_eq_single (slotOfIndex (harmonicIndex n negative))]
  · simp [initialSlotCharge]
  · intro r _ hr
    simp [initialSlotCharge, Ne.symm hr]
  · simp

private theorem rowMass_initialMajorantRow (caps : ℕ → Bool → ℚ) :
    rowMass (initialMajorantRow caps) = 20 * scaledCeil initialTail +
      ∑ i ∈ Finset.range 16, (scaledCeil (caps (i + 1) false) + scaledCeil (caps (i + 1) true)) := by
  unfold rowMass
  rw [← List.sum_toFinset _ (List.nodup_finRange 20), List.toFinset_finRange]
  let term (i : ℕ) (r : Fin 20) :=
    initialSlotCharge caps (i + 1) false r + initialSlotCharge caps (i + 1) true r
  have expand : (∑ r : Fin 20, packedSlot (initialMajorantRow caps) r) =
      ∑ r : Fin 20, (scaledCeil initialTail + ∑ i ∈ Finset.range 16, term i r) := by
    apply Finset.sum_congr rfl
    intro r _
    simp only [packedSlot, initialMajorantRow, Vector.getElem_ofFn, listRangeSum, term]
  have tails : (∑ _r : Fin 20, scaledCeil initialTail) = 20 * scaledCeil initialTail := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  rw [expand, Finset.sum_add_distrib, tails, Finset.sum_comm]
  apply congrArg (fun terms : ℕ => 20 * scaledCeil initialTail + terms)
  apply Finset.sum_congr rfl
  intro i _
  simp only [term, Finset.sum_add_distrib, sumInitialCharge]

private def initialMassBound (weight : ℕ → ℚ) : ℚ :=
  20 * ((majorantScale : ℚ) * initialTail + 1) +
    ∑ i ∈ Finset.range 16, ((majorantScale : ℚ) * (weight (i + 1) *
      ((27 / 20 : ℚ) * majorantRatio ^ (i + 1))) + 2)

private theorem rowMass_le_initialMassBound {lo hi : ℤ} (low : -323 ≤ lo) (ord : lo ≤ hi)
    (high : hi ≤ 323) (width : hi - lo ≤ 10) (weight : ℕ → ℚ)
    (wn : ∀ n, 0 ≤ weight n) :
    (rowMass (initialMajorantRow (fun n b => weight n * initialCoefficientCap lo hi n b)) : ℚ) ≤
      initialMassBound weight := by
  rw [rowMass_initialMajorantRow]
  push_cast
  apply add_le_add
    (mul_le_mul_of_nonneg_left (scaledCeil_le_add_one (by norm_num [initialTail, majorantRatio])) (by norm_num))
  apply Finset.sum_le_sum
  intro i _
  have hp := scaledCeil_le_add_one
    (mul_nonneg (wn (i + 1)) (coefficient_nonneg low ord high (i + 1) false))
  have hq := scaledCeil_le_add_one
    (mul_nonneg (wn (i + 1)) (coefficient_nonneg low ord high (i + 1) true))
  have hpair := mul_le_mul_of_nonneg_left
    (initialCoefficientPair_le width (Nat.zero_lt_succ i))
    (mul_nonneg (show (0 : ℚ) ≤ majorantScale from Nat.cast_nonneg _) (wn (i + 1)))
  rw [Nat.succ_eq_add_one] at hpair
  simp only [mul_add, mul_assoc] at hpair
  linarith only [hp, hq, hpair]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private theorem initialMassBoundP_lt : initialMassBound (fun _ => 1) <
    (majorantScale : ℚ) * majorantPCap := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private theorem initialMassBoundQ_lt : initialMassBound (fun n => n) <
    (majorantScale : ℚ) * majorantQCap := by decide +kernel

theorem initialMajorantMass_guard (t : ℕ) {lo hi : ℤ} (low : -323 ≤ lo) (ord : lo ≤ hi)
    (high : hi ≤ 323) (width : hi - lo ≤ 10) :
    (rowMass (initialMajorantRows t lo hi).1 : ℚ) < (majorantScale : ℚ) * majorantPCap ∧
      (rowMass (initialMajorantRows t lo hi).2.1 : ℚ) < (majorantScale : ℚ) * majorantQCap := by
  constructor
  · have u := (rowMass_le_initialMassBound low ord high width (fun _ => 1) (by norm_num)).trans_lt
      initialMassBoundP_lt
    simpa only [one_mul, initialMajorantRows] using u
  · exact (rowMass_le_initialMassBound low ord high width (fun n => n) (fun n => Nat.cast_nonneg n)).trans_lt
      initialMassBoundQ_lt

private theorem expArgument_guard {lo hi : ℤ} (low : -323 ≤ lo) (ord : lo ≤ hi)
    (high : hi ≤ 323) : expArgumentsInRange lo hi = true := by
  unfold expArgumentsInRange
  apply List.all_eq_true.mpr
  intro i hi
  have small : i + 1 ≤ 10 := List.mem_range.mp hi
  exact decide_eq_true ⟨expArgument_abs_le low ord high small false, expArgument_abs_le low ord high small true⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private theorem outerGeometricRatio_lt_one : outerGeometricRatio < 1 := by decide +kernel

/-- The original evaluator reaches its precise, unchanged final row
for every real source-cell index, without evaluating any cyclic powers. -/
theorem replayMajorantCellRow_eq_assembledWindow {t k : ℕ} (ht : t = 1 ∨ t = 2) (hk : k < 65) :
    replayMajorantCellRow t k = .ok (assembledWindow t (shiftLower k) (shiftUpper k)) := by
  obtain ⟨low, ord, high, width⟩ := shiftBounds hk
  have mass := initialMajorantMass_guard t low ord high width
  have exp := expArgument_guard low ord high
  have valid : ¬ ((t ≠ 1 ∧ t ≠ 2) ∨ k ≥ 65) := by omega
  unfold replayMajorantCellRow guardedMajorantRow assembledWindow
  simp only [ite_eq_right valid, ite_eq_right (not_not_intro mass), exp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    ite_eq_right (not_not_intro outerGeometricRatio_lt_one)]

end KiwiLean.R400.MajorantEnvelope

#print axioms KiwiLean.R400.MajorantEnvelope.initialMajorantMass_guard
#print axioms KiwiLean.R400.MajorantEnvelope.replayMajorantCellRow_eq_assembledWindow
