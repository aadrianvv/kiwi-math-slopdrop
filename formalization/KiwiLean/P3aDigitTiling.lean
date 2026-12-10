module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.List.OfFn
import Mathlib.Order.Preorder.Finite

/-! Digit decomposition for the finite-excess covering construction in P3a. -/

@[expose] public section

namespace KiwiLean.P3a

open Finset
open scoped BigOperators

/-- Base-b digit streams, with finite support expressed by a cutoff. -/
abbrev DigitStream (b : ℕ) :=
  {f : ℕ → ℕ // (∀ j, f j < b) ∧ ∃ N, ∀ j ≥ N, f j = 0}

/-- Evaluate a finite digit stream with the indicated positional weights. -/
noncomputable def digitWeight (v : ℕ) {b : ℕ} (w : DigitStream b) : ℕ := by
  classical
  exact ∑ j ∈ range (Nat.find w.property.2), w.val j * v^j

theorem digitWeight_cutoff (v : ℕ) {b : ℕ} (w : DigitStream b) {N : ℕ}
    (hN : ∀ j ≥ N, w.val j = 0) :
    digitWeight v w = ∑ j ∈ range N, w.val j * v^j := by
  classical
  unfold digitWeight
  apply sum_subset (range_mono (Nat.find_min' w.property.2 hN))
  intro j _ hj
  simp only [mem_range, not_lt] at hj
  rw [Nat.find_spec w.property.2 j hj, zero_mul]

/-- Interpret finite digits in their own base. -/
noncomputable def digitValue (b : ℕ) (w : DigitStream b) : ℕ := digitWeight b w

theorem digitValue_cutoff {b : ℕ} (w : DigitStream b) {N : ℕ}
    (hN : ∀ j ≥ N, w.val j = 0) :
    digitValue b w = ∑ j ∈ range N, w.val j * b^j := digitWeight_cutoff b w hN

private theorem ofDigits_ofFn (b N : ℕ) (f : ℕ → ℕ) :
    Nat.ofDigits b (List.ofFn (fun j : Fin N => f j.val)) =
      ∑ j ∈ range N, f j * b^j := by
  induction N generalizing f with
  | zero => simp
  | succ N ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons]
    have tail : (fun i : Fin N => f i.succ.val) = fun i => f (i.val+1) := rfl
    rw [tail, ih (f := fun k => f (k+1)), sum_range_succ', mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, pow_succ']
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro j _
    ac_rfl

/-- The base-b digit at a position, with zero beyond the leading digit. -/
def baseDigit (b n j : ℕ) : ℕ :=
  (Nat.digits b n).getD j 0

theorem baseDigit_zero_above (b n j : ℕ) (h : (Nat.digits b n).length ≤ j) :
    baseDigit b n j = 0 := by
  simp [baseDigit, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem baseDigit_lt {b : ℕ} (hb : 1 < b) (n j : ℕ) : baseDigit b n j < b := by
  by_cases hj : j < (Nat.digits b n).length
  · simpa [baseDigit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using
      Nat.digits_lt_base hb (List.getElem_mem hj)
  · rw [baseDigit_zero_above b n j (Nat.le_of_not_gt hj)]
    omega

def baseStream {b : ℕ} (hb : 1 < b) (n : ℕ) : DigitStream b :=
  ⟨baseDigit b n, baseDigit_lt hb n, (Nat.digits b n).length, baseDigit_zero_above b n⟩

theorem digitValue_baseStream {b : ℕ} (hb : 1 < b) (n : ℕ) :
    digitValue b (baseStream hb n) = n := by
  rw [digitValue_cutoff (baseStream hb n) (baseDigit_zero_above b n), ← ofDigits_ofFn]
  have he : List.ofFn (fun j : Fin (Nat.digits b n).length => baseDigit b n j.val) =
      Nat.digits b n := by
    apply List.ext_getElem (by simp)
    intro i _ hi
    simp [baseDigit,List.getD_eq_getElem?_getD]
  change Nat.ofDigits b (List.ofFn (fun j : Fin (Nat.digits b n).length => baseDigit b n j.val)) = n
  rw [he, Nat.ofDigits_digits]

private theorem digitValue_injective {b : ℕ} (hb : 1 < b) :
    Function.Injective (digitValue b) := by
  intro w v he
  obtain ⟨nw, hw⟩ := w.property.2
  obtain ⟨nv, hv⟩ := v.property.2
  let N := max nw nv
  have hw' (j) (hj : N ≤ j) := hw j ((le_max_left nw nv).trans hj)
  have hv' (j) (hj : N ≤ j) := hv j ((le_max_right nw nv).trans hj)
  rw [digitValue_cutoff w hw', digitValue_cutoff v hv', ← ofDigits_ofFn, ← ofDigits_ofFn] at he
  have he' := Nat.ofDigits_inj_of_len_eq hb (by simp)
    (fun d hd => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd; exact w.property.1 i.val)
    (fun d hd => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd; exact v.property.1 i.val) he
  have heq := List.ofFn_injective he'
  apply Subtype.ext
  funext j
  by_cases hj : j < N
  · exact congrFun heq (⟨j,hj⟩ : Fin N)
  · exact (hw' j (Nat.le_of_not_gt hj)).trans (hv' j (Nat.le_of_not_gt hj)).symm

theorem baseStream_digitValue {b : ℕ} (hb : 1 < b) (w : DigitStream b) :
    baseStream hb (digitValue b w) = w :=
  digitValue_injective hb (digitValue_baseStream hb _)

/-- Evaluate the base-b digits of an integer with new base v. -/
noncomputable def recode (v : ℕ) {b : ℕ} (hb : 1 < b) (n : ℕ) : ℕ :=
  digitWeight v (baseStream hb n)

@[simp] theorem recode_self {b : ℕ} (hb : 1 < b) (n : ℕ) : recode b hb n = n :=
  digitValue_baseStream hb n

/-- Integers whose digits outside T are zero. -/
def digitSet (b : ℕ) (T : Set ℕ) : Set ℕ :=
  {n | ∀ j, j ∉ T → baseDigit b n j = 0}

/-- A power has one nonzero digit, at its exponent. -/
theorem baseDigit_pow {b : ℕ} (hb : 1 < b) (k j : ℕ) :
    baseDigit b (b^k) j = if j = k then 1 else 0 := by
  let w : DigitStream b :=
    ⟨fun t => if t = k then 1 else 0, by
      intro t
      change (if t=k then 1 else 0) < b
      split <;> omega,
      k+1, by intro t ht; exact ite_eq_right (by omega)⟩
  have hw : digitValue b w = b^k := by
    rw [digitValue_cutoff w (N := k+1) (fun t ht => ite_eq_right (by omega))]
    change (∑ t ∈ range (k+1), (if t=k then 1 else 0) * b^t) = _
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range, Nat.lt_succ_self, ite_true]
  have h := congrArg (fun w : DigitStream b => w.val j) (baseStream_digitValue hb w)
  rwa [hw] at h

/-- A digit position allowed by T gives a power of b in the digit set. -/
theorem pow_mem_digitSet {b k : ℕ} (hb : 1 < b) {T : Set ℕ} (hk : k ∈ T) :
    b^k ∈ digitSet b T := by
  intro j hj
  exact (baseDigit_pow hb k j).trans (ite_eq_right (by rintro rfl; exact hj hk))

private abbrev MaskedDigits (b : ℕ) (T : Set ℕ) :=
  {w : DigitStream b // ∀ j, j ∉ T → w.val j = 0}

private noncomputable def digitSetEquiv {b : ℕ} (hb : 1 < b) (T : Set ℕ) :
    digitSet b T ≃ MaskedDigits b T where
  toFun n := ⟨baseStream hb n.val, n.property⟩
  invFun w := ⟨digitValue b w.val, by
    intro j hj
    change (baseStream hb (digitValue b w.val)).val j = 0
    rw [baseStream_digitValue]
    exact w.property j hj⟩
  left_inv n := Subtype.ext (digitValue_baseStream hb n.val)
  right_inv w := Subtype.ext (baseStream_digitValue hb w.val)

section Cover

variable {ι : Type*} [Fintype ι] {shift : ι → ℕ} {T : Set ℕ}

/-- A choice of one actual covering copy at each position and a bound beyond
which that copy is unique. -/
structure DigitCover (shift : ι → ℕ) (T : Set ℕ) where
  primary : ∀ j : ℕ, {i : ι // shift i ≤ j ∧ j - shift i ∈ T}
  cutoff : ℕ
  uniqueAfter : ∀ j ≥ cutoff, ∀ i, shift i ≤ j → j - shift i ∈ T → i = (primary j).val

variable (C : DigitCover shift T)

/-- All covering copies other than the chosen primary ones. -/
abbrev ExtraSlot :=
  {p : Fin C.cutoff × ι // shift p.2 ≤ p.1.val ∧
    p.1.val - shift p.2 ∈ T ∧ p.2 ≠ (C.primary p.1.val).val}

noncomputable instance : Fintype (ExtraSlot C) := by
  classical
  unfold ExtraSlot
  infer_instance

omit [Fintype ι] in
private theorem extra_lt {j : ℕ} {i : ι} (hi : shift i ≤ j) (ht : j - shift i ∈ T)
    (hp : i ≠ (C.primary j).val) : j < C.cutoff :=
  lt_of_not_ge fun hj => hp (C.uniqueAfter j hj i hi ht)

private def extraSlot {j : ℕ} {i : ι} (hi : shift i ≤ j) (ht : j - shift i ∈ T)
    (hp : i ≠ (C.primary j).val) : ExtraSlot C :=
  ⟨(⟨j,extra_lt C hi ht hp⟩,i),hi,ht,hp⟩

abbrev DigitInputs (b : ℕ) (T : Set ℕ) :=
  {x : ι → ℕ // ∀ i, x i ∈ digitSet b T}

private theorem lengths_le {b : ℕ} (x : DigitInputs (ι := ι) b T) (i : ι) :
    (Nat.digits b (x.val i)).length ≤ univ.sup (fun i => (Nat.digits b (x.val i)).length) :=
  le_sup (f := fun i => (Nat.digits b (x.val i)).length) (mem_univ i)

private theorem shift_le (i : ι) : shift i ≤ univ.sup shift :=
  le_sup (f := shift) (mem_univ i)

include C in
/-- Finite shifts covering every position supply arbitrarily large allowed
positions, hence an infinite digit set. -/
theorem digitSet_infinite {b : ℕ} (hb : 1 < b) : (digitSet b T).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  let j := n + univ.sup shift
  let k := j - shift (C.primary j).val
  have hk : k ∈ T := (C.primary j).property.2
  have hn : n ≤ k := by
    have h := shift_le (shift := shift) (C.primary j).val
    dsimp [j,k] at *
    omega
  have hnk : n < b^k := (Nat.lt_two_pow_self (n := n)).trans_le
    ((Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans (Nat.pow_le_pow_left hb k))
  exact ⟨b^k,pow_mem_digitSet hb hk,hnk⟩

private def primaryStream {b : ℕ} (hb : 1 < b) (x : DigitInputs (ι := ι) b T) :
    DigitStream b := by
  let f (j : ℕ) := baseDigit b (x.val (C.primary j).val) (j - shift (C.primary j).val)
  refine ⟨f, fun j => baseDigit_lt hb _ _, ?_⟩
  refine ⟨univ.sup (fun i => (Nat.digits b (x.val i)).length) + univ.sup shift, ?_⟩
  intro j hj
  exact baseDigit_zero_above _ _ _ (by
    have hi := lengths_le x (C.primary j).val
    have he := shift_le (shift := shift) (C.primary j).val
    omega)

private def extraDigits {b : ℕ} (hb : 1 < b) (x : DigitInputs (ι := ι) b T)
    (p : ExtraSlot C) : Fin b :=
  ⟨baseDigit b (x.val p.val.2) (p.val.1.val - shift p.val.2), baseDigit_lt hb _ _⟩

private noncomputable def inputDigit {b : ℕ} (n : ℕ) (g : ExtraSlot C → Fin b)
    (i : ι) (t : ℕ) : ℕ := by
  classical
  exact if ht : t ∈ T then
    if hp : i = (C.primary (shift i+t)).val then baseDigit b n (shift i+t)
    else (g (extraSlot C (by omega) (by simpa using ht) hp)).val
  else 0

private noncomputable def inputStream {b : ℕ} (hb : 1 < b) (n : ℕ)
    (g : ExtraSlot C → Fin b) (i : ι) : MaskedDigits b T := by
  classical
  refine ⟨⟨inputDigit C n g i, ?_, ?_⟩, ?_⟩
  · intro t
    unfold inputDigit
    split
    · split
      · exact baseDigit_lt hb _ _
      · exact Fin.isLt _
    · omega
  · refine ⟨max C.cutoff (Nat.digits b n).length, ?_⟩
    intro t ht
    unfold inputDigit
    split
    · rename_i hT
      have he : i = (C.primary (shift i+t)).val :=
        C.uniqueAfter _ (by omega) i (by omega) (by simpa using hT)
      rw [dite_eq_left he]
      exact baseDigit_zero_above _ _ _ (by omega)
    · rfl
  · intro t ht
    exact dite_eq_right ht

omit [Fintype ι] in
private theorem inputStream_primary {b : ℕ} (hb : 1 < b) (n : ℕ)
    (g : ExtraSlot C → Fin b) (j : ℕ) :
    (inputStream C hb n g (C.primary j).val).val.val (j - shift (C.primary j).val) =
      baseDigit b n j := by
  classical
  have h := (C.primary j).property
  have he : shift (C.primary j).val + (j - shift (C.primary j).val) = j := by omega
  change inputDigit C n g (C.primary j).val (j - shift (C.primary j).val) = _
  unfold inputDigit
  rw [dite_eq_left h.2]
  have hp := congrArg (fun j => (C.primary j).val) he
  rw [dite_eq_left hp.symm, he]

omit [Fintype ι] in
private theorem inputStream_extra {b : ℕ} (hb : 1 < b) (n : ℕ)
    (g : ExtraSlot C → Fin b) (p : ExtraSlot C) :
    (inputStream C hb n g p.val.2).val.val (p.val.1.val - shift p.val.2) = (g p).val := by
  classical
  have h := p.property
  have he : shift p.val.2 + (p.val.1.val - shift p.val.2) = p.val.1.val := by omega
  change inputDigit C n g p.val.2 (p.val.1.val - shift p.val.2) = _
  unfold inputDigit
  rw [dite_eq_left h.2.1]
  split
  · rename_i hp
    exact (h.2.2 (hp.trans (congrArg (fun j => (C.primary j).val) he))).elim
  · apply congrArg (fun p => (g p).val)
    apply Subtype.ext
    exact Prod.ext (Fin.ext he) rfl

private noncomputable def splitInverse {b : ℕ} (hb : 1 < b) (n : ℕ)
    (g : ExtraSlot C → Fin b) : DigitInputs (ι := ι) b T :=
  ⟨fun i => ((digitSetEquiv hb T).symm (inputStream C hb n g i)).val,
    fun i => ((digitSetEquiv hb T).symm (inputStream C hb n g i)).property⟩

omit [Fintype ι] in
private theorem splitInverse_digit {b : ℕ} (hb : 1 < b) (n : ℕ)
    (g : ExtraSlot C → Fin b) (i : ι) (t : ℕ) :
    baseDigit b ((splitInverse C hb n g).val i) t =
      (inputStream C hb n g i).val.val t :=
  congrArg (fun w : DigitStream b => w.val t)
    (baseStream_digitValue hb (inputStream C hb n g i).val)

private theorem inputDigit_split {b : ℕ} (hb : 1 < b) (x : DigitInputs (ι := ι) b T) (i : ι) (t : ℕ) :
    inputDigit C (digitValue b (primaryStream C hb x)) (extraDigits C hb x) i t =
      baseDigit b (x.val i) t := by
  classical
  unfold inputDigit
  split
  · split
    · rename_i hp
      rw [show baseDigit b (digitValue b (primaryStream C hb x)) (shift i+t) =
        (primaryStream C hb x).val (shift i+t) from
        congrArg (fun w : DigitStream b => w.val (shift i+t))
          (baseStream_digitValue hb (primaryStream C hb x))]
      change baseDigit b (x.val (C.primary (shift i+t)).val)
        (shift i+t-shift (C.primary (shift i+t)).val) = _
      rw [← hp, Nat.add_sub_cancel_left]
    · change baseDigit b (x.val i) (shift i+t-shift i) = _
      rw [Nat.add_sub_cancel_left]
  · rename_i ht
    exact (x.property i t ht).symm

/-- Ordered inputs split uniquely into the unrestricted number read from
primary copies and arbitrary digits on the finite set of extra copies. -/
@[no_expose] noncomputable def digitSplit {b : ℕ} (hb : 1 < b) :
    DigitInputs (ι := ι) b T ≃ ℕ × (ExtraSlot C → Fin b) where
  toFun x := (digitValue b (primaryStream C hb x), extraDigits C hb x)
  invFun ng := splitInverse C hb ng.1 ng.2
  left_inv x := by
    apply Subtype.ext
    funext i
    let n := digitValue b (primaryStream C hb x)
    let g := extraDigits C hb x
    have he : baseStream hb ((splitInverse C hb n g).val i) = baseStream hb (x.val i) := by
      apply Subtype.ext
      funext t
      exact (splitInverse_digit C hb n g i t).trans (inputDigit_split C hb x i t)
    simpa only [digitValue_baseStream] using congrArg (digitValue b) he
  right_inv ng := by
    obtain ⟨n,g⟩ := ng
    apply Prod.ext
    · have he : primaryStream C hb (splitInverse C hb n g) = baseStream hb n := by
        apply Subtype.ext
        funext j
        change baseDigit b ((splitInverse C hb n g).val (C.primary j).val)
          (j - shift (C.primary j).val) = _
        rw [splitInverse_digit, inputStream_primary]
        rfl
      change digitValue b (primaryStream C hb (splitInverse C hb n g)) = n
      rw [he, digitValue_baseStream]
    · funext p
      apply Fin.ext
      change baseDigit b ((splitInverse C hb n g).val p.val.2)
        (p.val.1.val - shift p.val.2) = (g p).val
      rw [splitInverse_digit, inputStream_extra]


/-- The contribution from the non-primary copies, evaluated at a new base. -/
noncomputable def weightedExtraCost {b : ℕ} (v : ℕ) (g : ExtraSlot C → Fin b) : ℕ :=
  ∑ p, (g p).val * v^p.val.1.val

/-- The total contribution from the non-primary copies. -/
noncomputable def extraCost {b : ℕ} (g : ExtraSlot C → Fin b) : ℕ :=
  weightedExtraCost C b g

private def slotTerm {b : ℕ} (v : ℕ) (x : DigitInputs (ι := ι) b T) (j : ℕ) (i : ι) : ℕ :=
  if shift i ≤ j then baseDigit b (x.val i) (j - shift i) * v^j else 0

omit [Fintype ι] in
private theorem input_recode_cutoff {b : ℕ} (hb : 1 < b) (v K : ℕ)
    (x : DigitInputs (ι := ι) b T) (i : ι)
    (hK : (Nat.digits b (x.val i)).length + shift i ≤ K) :
    v^shift i * recode v hb (x.val i) = ∑ j ∈ range K, slotTerm (shift := shift) v x j i := by
  have he : shift i + (K-shift i) = K := by omega
  unfold recode
  rw [digitWeight_cutoff v _ (N := K-shift i) (fun j hj =>
    baseDigit_zero_above _ _ _ (by omega)), mul_sum]
  have h0 : ∑ j ∈ range (shift i), slotTerm (shift := shift) v x j i = 0 := by
    apply sum_eq_zero
    intro j hj
    simp [slotTerm, Nat.not_le_of_lt (mem_range.mp hj)]
  conv_rhs => rw [← he, sum_range_add, h0, zero_add]
  apply sum_congr rfl
  intro j _
  simp [baseStream, slotTerm, pow_add]
  ac_rfl

omit [Fintype ι] in
open Classical in
private theorem slotTerm_decompose {b : ℕ} (v : ℕ) (x : DigitInputs (ι := ι) b T)
    (j : ℕ) (i : ι) :
    slotTerm (shift := shift) v x j i =
      (if i = (C.primary j).val then
        baseDigit b (x.val (C.primary j).val) (j-shift (C.primary j).val) * v^j else 0) +
      (if shift i ≤ j ∧ j-shift i ∈ T ∧ i ≠ (C.primary j).val
        then slotTerm (shift := shift) v x j i else 0) := by
  classical
  by_cases hp : i = (C.primary j).val
  · subst i
    simp [slotTerm, (C.primary j).property.1]
  · by_cases hs : shift i ≤ j
    · by_cases hT : j-shift i ∈ T
      · simp [hp, hs, hT]
      · simp [hp, hs, hT, slotTerm, x.property i _ hT]
    · simp [hp, hs, slotTerm]


open Classical in
private theorem sum_extra_slots {b : ℕ} (hb : 1 < b) (v K : ℕ) (hK : C.cutoff ≤ K)
    (x : DigitInputs (ι := ι) b T) :
    (∑ j ∈ range K, ∑ i : ι,
      if shift i ≤ j ∧ j-shift i ∈ T ∧ i ≠ (C.primary j).val
      then slotTerm (shift := shift) v x j i else 0) =
      weightedExtraCost C v (extraDigits C hb x) := by
  classical
  rw [← sum_product']
  let good (p : ℕ × ι) := shift p.2 ≤ p.1 ∧ p.1-shift p.2 ∈ T ∧
    p.2 ≠ (C.primary p.1).val
  let S := (range K ×ˢ (univ : Finset ι)).filter good
  change (∑ p ∈ range K ×ˢ (univ : Finset ι),
    if good p then slotTerm (shift := shift) v x p.1 p.2 else 0) = _
  rw [← sum_filter]
  change (∑ p ∈ S, slotTerm (shift := shift) v x p.1 p.2) = _
  let f (p : ℕ × ι) (hp : p ∈ S) : ExtraSlot C := by
    have h := (mem_filter.mp hp).2
    exact extraSlot C h.1 h.2.1 h.2.2
  apply sum_bij f
  · exact fun _ _ => mem_univ _
  · intro p hp q hq he
    exact Prod.ext (congrArg (fun z : ExtraSlot C => z.val.1.val) he)
      (congrArg (fun z : ExtraSlot C => z.val.2) he)
  · intro p _
    let q : ℕ × ι := (p.val.1.val,p.val.2)
    have hq : q ∈ S := by
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (p.val.1.isLt.trans_le hK),
        mem_univ _⟩, p.property⟩
    exact ⟨q,hq,Subtype.ext (Prod.ext (Fin.ext rfl) rfl)⟩
  · intro p hp
    simp [slotTerm, ((mem_filter.mp hp).2).1, extraDigits, f, extraSlot]

/-- The positional reweighting law for the entire ordered digit split.
The new base need not be a radix because the identity is an evaluation
of each digit contribution. -/
theorem digitSplit_recode {b : ℕ} (hb : 1 < b) (v : ℕ)
    (x : DigitInputs (ι := ι) b T) :
    (∑ i, v^shift i * recode v hb (x.val i)) =
      recode v hb ((digitSplit C hb x).1) + weightedExtraCost C v ((digitSplit C hb x).2) := by
  classical
  let N := univ.sup (fun i => (Nat.digits b (x.val i)).length)
  let K := max C.cutoff (N + univ.sup shift)
  have hK (i : ι) : (Nat.digits b (x.val i)).length + shift i ≤ K :=
    (Nat.add_le_add (lengths_le x i) (shift_le i)).trans (le_max_right _ _)
  have hprim (j : ℕ) (hj : K ≤ j) : (primaryStream C hb x).val j = 0 := by
    change baseDigit b (x.val (C.primary j).val) (j - shift (C.primary j).val) = 0
    exact baseDigit_zero_above _ _ _ (by have hh := hK (C.primary j).val; omega)
  calc
    _ = ∑ i : ι, ∑ j ∈ range K, slotTerm (shift := shift) v x j i := by
      exact sum_congr rfl (fun i _ => input_recode_cutoff hb v K x i (hK i))
    _ = ∑ j ∈ range K, ∑ i : ι, slotTerm (shift := shift) v x j i := sum_comm
    _ = (∑ j ∈ range K, (primaryStream C hb x).val j * v^j) +
        (∑ j ∈ range K, ∑ i : ι,
          if shift i ≤ j ∧ j-shift i ∈ T ∧ i ≠ (C.primary j).val
          then slotTerm (shift := shift) v x j i else 0) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      calc
        _ = ∑ i : ι,
            ((if i = (C.primary j).val then (primaryStream C hb x).val j * v^j else 0) +
             (if shift i ≤ j ∧ j-shift i ∈ T ∧ i ≠ (C.primary j).val
               then slotTerm (shift := shift) v x j i else 0)) :=
          sum_congr rfl (fun i _ => slotTerm_decompose C v x j i)
        _ = _ := by rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _)]
    _ = _ := by
      change _ = recode v hb (digitValue b (primaryStream C hb x)) +
        weightedExtraCost C v (extraDigits C hb x)
      rw [sum_extra_slots C hb v K (le_max_left _ _) x, recode, baseStream_digitValue,
        digitWeight_cutoff v _ hprim]

/-- The weighted sum is the canonical unrestricted value plus the extra cost. -/
theorem digitSplit_value {b : ℕ} (hb : 1 < b) (x : DigitInputs (ι := ι) b T) :
    (∑ i, b^shift i * x.val i) = (digitSplit C hb x).1 + extraCost C ((digitSplit C hb x).2) := by
  simpa only [recode_self, extraCost] using digitSplit_recode C hb b x

#print axioms digitSplit_value
#print axioms digitSplit_recode

end Cover

end KiwiLean.P3a
