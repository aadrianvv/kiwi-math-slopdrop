module

public import KiwiLean.P3aRadix
public import KiwiLean.P3aDigitTiling
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Interpret a family of numerals in independent mixed-radix slots. -/

public section
namespace KiwiLean.P3a

open Finset
variable {ι : Type*} [Fintype ι] {q : ι → ℕ} {b : ℕ}

private def zeroSlots (hq : ∀ s, 1 < q s) (s : ι) : Fin (q s) :=
  ⟨0, Nat.zero_lt_of_lt (hq s)⟩

private theorem pack_zero (R : RadixCoding q b) (hq : ∀ s, 1 < q s) :
    (R.pack (zeroSlots hq)).val = 0 := by
  rw [R.value]
  simp [zeroSlots]

private theorem unpack_zero (R : RadixCoding q b) (hb : 1 < b) (hq : ∀ s, 1 < q s) :
    R.pack.symm ⟨0, Nat.zero_lt_of_lt hb⟩ = zeroSlots hq := by
  apply R.pack.injective
  rw [Equiv.apply_symm_apply]
  exact Fin.ext (pack_zero R hq).symm

/-- A column of slot digits before applying the mixed-radix digit coding. -/
@[expose] def slotColumn (xs : ∀ s, DigitStream (q s)) (j : ℕ) (s : ι) : Fin (q s) :=
  ⟨(xs s).val j, (xs s).property.1 j⟩

/-- A digit of the full base as an element of its finite alphabet. -/
@[expose] def fullColumn (x : DigitStream b) (j : ℕ) : Fin b :=
  ⟨x.val j, x.property.1 j⟩

noncomputable def commonCutoff (xs : ∀ s, DigitStream (q s)) : ℕ := by
  classical
  exact ∑ s, Nat.find (xs s).property.2

theorem above_commonCutoff (xs : ∀ s, DigitStream (q s)) (s : ι)
    {j : ℕ} (hj : commonCutoff xs ≤ j) : (xs s).val j = 0 := by
  classical
  have hfind : Nat.find (xs s).property.2 ≤ commonCutoff xs := by
    unfold commonCutoff
    exact Finset.single_le_sum (f := fun t => Nat.find (xs t).property.2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
  exact Nat.find_spec (xs s).property.2 j (hfind.trans hj)

/-- Pack one column at a time. Simultaneous zero tails remain zero. -/
def packStreams (R : RadixCoding q b) (hq : ∀ s, 1 < q s) (xs : ∀ s, DigitStream (q s)) :
    DigitStream b := by
  refine ⟨fun j => (R.pack (slotColumn xs j)).val, fun j => (R.pack (slotColumn xs j)).isLt,
    ⟨commonCutoff xs, fun j hj => ?_⟩⟩
  have he : slotColumn xs j = zeroSlots hq := by
    funext s
    exact Fin.ext (above_commonCutoff xs s hj)
  change (R.pack (slotColumn xs j)).val = 0
  rw [he, pack_zero]

/-- Unpack the full-base digits independently in each column. -/
def unpackStreams (R : RadixCoding q b) (hb : 1 < b) (hq : ∀ s, 1 < q s)
    (x : DigitStream b) (s : ι) : DigitStream (q s) := by
  refine ⟨fun j => (R.pack.symm (fullColumn x j) s).val,
    fun j => (R.pack.symm (fullColumn x j) s).isLt, ?_⟩
  obtain ⟨N, hN⟩ := x.property.2
  refine ⟨N, fun j hj => ?_⟩
  have he : fullColumn x j = ⟨0, Nat.zero_lt_of_lt hb⟩ := Fin.ext (hN j hj)
  change (R.pack.symm (fullColumn x j) s).val = 0
  rw [he, unpack_zero R hb hq]
  rfl

@[simp] theorem unpackStreams_packStreams (R : RadixCoding q b) (hb : 1 < b)
    (hq : ∀ s, 1 < q s) (xs : ∀ s, DigitStream (q s)) :
    unpackStreams R hb hq (packStreams R hq xs) = xs := by
  funext s
  apply Subtype.ext
  funext j
  exact congrArg (fun c : (∀ s, Fin (q s)) => (c s).val) (R.pack.symm_apply_apply (slotColumn xs j))

@[simp] theorem packStreams_unpackStreams (R : RadixCoding q b) (hb : 1 < b)
    (hq : ∀ s, 1 < q s) (x : DigitStream b) :
    packStreams R hq (unpackStreams R hb hq x) = x := by
  apply Subtype.ext
  funext j
  exact congrArg Fin.val (R.pack.apply_symm_apply (fullColumn x j))

private noncomputable def numeralEquiv {a : ℕ} (ha : 1 < a) : DigitStream a ≃ ℕ where
  toFun := digitValue a
  invFun := baseStream ha
  left_inv := baseStream_digitValue ha
  right_inv := digitValue_baseStream ha

/-- Pack each source numeral's digits into its slot, obtaining exactly one full numeral. -/
noncomputable def mixNumerals (R : RadixCoding q b) (hb : 1 < b) (hq : ∀ s, 1 < q s) :
    (ι → ℕ) ≃ ℕ :=
  (Equiv.piCongrRight (fun s => (numeralEquiv (hq s)).symm)).trans
    (({ toFun := packStreams R hq
        invFun := unpackStreams R hb hq
        left_inv := unpackStreams_packStreams R hb hq
        right_inv := packStreams_unpackStreams R hb hq } :
      (∀ s, DigitStream (q s)) ≃ DigitStream b).trans (numeralEquiv hb))

/-- The full-base numeral has precisely the packed columns. -/
theorem mixNumerals_digit (R : RadixCoding q b) (hb : 1 < b) (hq : ∀ s, 1 < q s)
    (xs : ι → ℕ) (j : ℕ) :
    fullColumn (baseStream hb (mixNumerals R hb hq xs)) j =
      R.pack (slotColumn (fun s => baseStream (hq s) (xs s)) j) := by
  change fullColumn (baseStream hb (digitValue b (packStreams R hq
    (fun s => baseStream (hq s) (xs s))))) j = _
  rw [baseStream_digitValue]
  rfl

/-- Decoding the full numeral recovers each component of each packed column. -/
theorem mixNumerals_symm_digit (R : RadixCoding q b) (hb : 1 < b) (hq : ∀ s, 1 < q s)
    (n : ℕ) (j : ℕ) :
    slotColumn (fun s => baseStream (hq s) ((mixNumerals R hb hq).symm n s)) j =
      R.pack.symm (fullColumn (baseStream hb n) j) := by
  apply R.pack.injective
  rw [R.pack.apply_symm_apply, ← mixNumerals_digit R hb hq, Equiv.apply_symm_apply]

/-- At any common cutoff, the packed numeral is the finite sum of the
individual slot digits in each column, with their full positional weights. -/
theorem mixNumerals_eq_columns (R : RadixCoding q b) (hb : 1 < b) (hq : ∀ s, 1 < q s)
    (xs : ι → ℕ) {N : ℕ}
    (hN : ∀ s j, N ≤ j → (baseStream (hq s) (xs s)).val j = 0) :
    mixNumerals R hb hq xs =
      ∑ j ∈ range N, ∑ s, (baseStream (hq s) (xs s)).val j * R.place s * b ^ j := by
  let ys := fun s => baseStream (hq s) (xs s)
  have hfull (j : ℕ) (hj : N ≤ j) : (packStreams R hq ys).val j = 0 := by
    change (R.pack (slotColumn ys j)).val = 0
    rw [R.value]
    exact Finset.sum_eq_zero (fun s _ => by rw [show (slotColumn ys j s).val = 0 from hN s j hj, mul_zero])
  change digitValue b (packStreams R hq ys) = ∑ j ∈ range N, ∑ s, (ys s).val j * R.place s * b ^ j
  rw [digitValue_cutoff _ hfull]
  apply Finset.sum_congr rfl
  intro j _
  change (R.pack (slotColumn ys j)).val * b ^ j = _
  rw [R.value, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun s _ => by rw [show (slotColumn ys j s).val = (ys s).val j from rfl,
    Nat.mul_comm (R.place s)])

/-- With the weights for each slot, the packed numeral is the sum of the
source digit streams evaluated at powers of the full base. -/
theorem mixNumerals_eq_sum (R : RadixCoding q b) (hb : 1 < b) (hq : ∀ s, 1 < q s)
    (xs : ι → ℕ) :
    mixNumerals R hb hq xs = ∑ s, R.place s * recode b (hq s) (xs s) := by
  let ys := fun s => baseStream (hq s) (xs s)
  let N := commonCutoff ys
  have hN (s : ι) (j : ℕ) (hj : N ≤ j) : (ys s).val j = 0 := above_commonCutoff ys s hj
  rw [mixNumerals_eq_columns R hb hq xs hN, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  change ∑ j ∈ range N, (ys s).val j * R.place s * b ^ j = R.place s * digitWeight b (ys s)
  rw [digitWeight_cutoff b _ (hN s), Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ac_rfl)

#print axioms mixNumerals
#print axioms mixNumerals_digit
#print axioms mixNumerals_symm_digit
#print axioms mixNumerals_eq_columns
#print axioms mixNumerals_eq_sum

end KiwiLean.P3a
