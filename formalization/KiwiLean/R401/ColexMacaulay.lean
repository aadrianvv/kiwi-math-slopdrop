module

public import KiwiLean.R401.ColexBlocks
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Find

@[expose] public section

/-!
# R401: the greedy binomial formula for colex block capacity

Section 2 of `results/algebra-and-coding/r401-gorenstein-hilbert-projections/PROOF.md`.
At the first missing monomial, pulling off the largest factor separates
the complete blocks for smaller variables from the remaining initial block.
Pascal's formula counts the complete blocks. Padding with the least
variable then raises both entries of each greedy binomial.
-/

namespace KiwiLean.R401.ColexShadow

open scoped BigOperators
open Monomial

/-- Some top binomial of positive degree exceeds the requested rank. -/
theorem exists_top_binomial_above (k s : ℕ) :
    ∃ a : ℕ, s < (a + k + 1).choose (k + 1) := by
  refine ⟨s, ?_⟩
  suffices s + 1 ≤ (s + k + 1).choose (k + 1) by omega
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show s + (k + 1) + 1 = (s + k + 1) + 1 by omega, Nat.choose_succ_succ']
    exact ih.trans (Nat.le_add_right _ _)

/-- The top binomial in degree `k+1` has upper index
`greedyTop k s + k`. Search for the first strictly larger binomial. -/
def greedyTop (k s : ℕ) : ℕ := Nat.find (exists_top_binomial_above k s)

theorem greedyTop_eq_of_interval {k s a : ℕ}
    (lo : (a + k).choose (k + 1) ≤ s)
    (hi : s < (a + k + 1).choose (k + 1)) :
    greedyTop k s = a := by
  apply (Nat.find_eq_iff (exists_top_binomial_above k s)).mpr
  refine ⟨hi, fun b hb htooSmall => ?_⟩
  have monotone : (b + k + 1).choose (k + 1) ≤ (a + k).choose (k + 1) :=
    Nat.choose_le_choose _ (by omega)
  exact (not_lt_of_ge (monotone.trans lo)) htooSmall

theorem greedyTop_interval (k s : ℕ) :
    ((greedyTop k s) + k).choose (k + 1) ≤ s ∧
      s < ((greedyTop k s) + k + 1).choose (k + 1) := by
  constructor
  · rcases ha : greedyTop k s with _ | a
    · simp [Nat.choose_succ_self]
    · have hnot := Nat.find_min (exists_top_binomial_above k s) (m := a) (by
        change a < greedyTop k s
        omega)
      rw [show a + 1 + k = a + k + 1 by omega]
      exact le_of_not_gt hnot
  · exact Nat.find_spec (exists_top_binomial_above k s)

/-- Macaulay raising, computed by the greedy binomial expansion.
The degree-zero sentinel is only used once the positive-degree
recursive expansion is exhausted. -/
def macaulayRaise : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, s =>
    let a := greedyTop k s
    (a + k + 1).choose (k + 2) +
      macaulayRaise k (s - (a + k).choose (k + 1))

theorem macaulayRaise_step {k s a : ℕ}
    (lo : (a + k).choose (k + 1) ≤ s)
    (hi : s < (a + k + 1).choose (k + 1)) :
    macaulayRaise (k + 1) s =
      (a + k + 1).choose (k + 2) +
        macaulayRaise k (s - (a + k).choose (k + 1)) := by
  simp only [macaulayRaise, greedyTop_eq_of_interval lo hi]

@[simp] theorem macaulayRaise_zero (k : ℕ) : macaulayRaise k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [macaulayRaise_step (a := 0)]
    · simpa [Nat.choose_succ_self] using ih
    · simp [Nat.choose_succ_self]
    · simp

theorem macaulayRaise_choose (a k : ℕ) :
    macaulayRaise (k + 1) ((a + k).choose (k + 1)) =
      (a + k + 1).choose (k + 2) := by
  rw [macaulayRaise_step (a := a) le_rfl]
  · simp
  · rw [Nat.choose_succ_succ']
    exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))

/-- The residual is smaller than the next available term of one lower degree,
so the upper entry decreases at the next greedy step. -/
theorem greedy_remainder_lt {k s a : ℕ}
    (hi : s < (a + k + 1).choose (k + 1)) :
    s - (a + k).choose (k + 1) < (a + k).choose k := by
  have positive : 0 < (a + k).choose k := Nat.choose_pos (by omega)
  rw [Nat.choose_succ_succ'] at hi
  omega

/-- The selected upper binomial index strictly decreases when a second
greedy term is read, as in the usual Macaulay representation. -/
theorem greedyTop_strict_upper_drop (k s : ℕ) :
    let a := greedyTop (k + 1) s
    let remainder := s - (a + (k + 1)).choose (k + 2)
    greedyTop k remainder + k < a + (k + 1) := by
  dsimp only
  let a := greedyTop (k + 1) s
  let remainder := s - (a + (k + 1)).choose (k + 2)
  change greedyTop k remainder + k < a + (k + 1)
  have bound : remainder < (a + k + 1).choose (k + 1) := by
    exact greedy_remainder_lt (greedyTop_interval (k + 1) s).2
  have found : greedyTop k remainder ≤ a :=
    Nat.find_min' (exists_top_binomial_above k remainder) bound
  omega

@[simp] theorem macaulayRaise_one (s : ℕ) :
    macaulayRaise 1 s = (s + 1).choose 2 := by
  rw [macaulayRaise_step (a := s) (k := 0)]
  · rfl
  · simp
  · simp

namespace Monomial

variable {v k : ℕ}

def emptyMonomial (v : ℕ) : Monomial v 0 :=
  ⟨toLex (fun i => i.elim0), fun i => i.elim0⟩

theorem eq_emptyMonomial (w : Monomial v 0) : w = emptyMonomial v := by
  ext i
  exact i.elim0

/-- Largest factor of the descending tuple. -/
def top (w : Monomial v (k + 1)) : Fin (v + 1) := w.factor 0

/-- Removing the largest factor also shrinks the alphabet to that factor. -/
def tail (w : Monomial v (k + 1)) : Monomial w.top.val k :=
  ⟨toLex (fun i => ⟨(w.factor i.succ).val,
    Nat.lt_succ_of_le (w.factor_antitone (Fin.zero_le i.succ))⟩),
   fun _ _ h => w.factor_antitone (Fin.succ_le_succ_iff.mpr h)⟩

/-- Insert the selected largest variable before a tail over its smaller alphabet. -/
def prepend (a : Fin (v + 1)) (u : Monomial a.val k) : Monomial v (k + 1) :=
  ⟨toLex (Fin.cases a (fun i =>
    ⟨(u.factor i).val, ((u.factor i).isLt).trans_le (Nat.succ_le_of_lt a.isLt)⟩)),
  by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases (fun _ => le_rfl) (fun j _ => ?_) j
      change (u.factor j).val ≤ a.val
      exact Nat.le_of_lt_succ (u.factor j).isLt
    · refine Fin.cases (fun hij => ?_) (fun j hij => ?_) j
      · exact False.elim (Nat.not_succ_le_zero _ hij)
      · exact u.factor_antitone (Fin.succ_le_succ_iff.mp hij)⟩

@[simp] theorem top_prepend (a : Fin (v + 1)) (u : Monomial a.val k) :
    (prepend a u).top = a := rfl

@[simp] theorem factor_prepend_zero (a : Fin (v + 1)) (u : Monomial a.val k) :
    (prepend a u).factor 0 = a := rfl

@[simp] theorem factor_prepend_succ_val (a : Fin (v + 1)) (u : Monomial a.val k)
    (i : Fin k) : ((prepend a u).factor i.succ).val = (u.factor i).val := rfl

@[simp] theorem factor_tail_val (w : Monomial v (k + 1)) (i : Fin k) :
    (w.tail.factor i).val = (w.factor i.succ).val := rfl

@[simp] theorem tail_prepend (a : Fin (v + 1)) (u : Monomial a.val k) :
    (prepend a u).tail = u := by
  apply Monomial.ext
  intro i
  rfl

@[simp] theorem prepend_top_tail (w : Monomial v (k + 1)) :
    prepend w.top w.tail = w := by
  apply Monomial.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · apply Fin.ext
    rfl

/-- Partition all positive-degree monomials by their largest factor. -/
def splitTop (v k : ℕ) : Monomial v (k + 1) ≃ (Σ a : Fin (v + 1), Monomial a.val k) where
  toFun w := ⟨w.top, w.tail⟩
  invFun u := prepend u.1 u.2
  left_inv := prepend_top_tail
  right_inv := by
    rintro ⟨a,u⟩
    change (⟨a, (prepend a u).tail⟩ : Σ a : Fin (v + 1), Monomial a.val k) = ⟨a,u⟩
    rw [tail_prepend]

theorem lt_of_top_lt {w u : Monomial v (k + 1)} (h : w.top < u.top) : w < u :=
  lt_iff_first_difference.mpr ⟨0, fun j hj => False.elim ((Fin.not_lt_zero j) hj), h⟩

theorem top_le_of_lt {w u : Monomial v (k + 1)} (h : w < u) : w.top ≤ u.top := by
  obtain ⟨i, prior, difference⟩ := lt_iff_first_difference.mp h
  by_cases z : i = 0
  · exact (z ▸ difference).le
  · exact (prior 0 (Fin.pos_iff_ne_zero.mpr z)).le

@[simp] theorem prepend_lt_prepend_same (a : Fin (v + 1)) {u w : Monomial a.val k} :
    prepend a u < prepend a w ↔ u < w := by
  constructor
  · intro h
    obtain ⟨i, prior, difference⟩ := lt_iff_first_difference.mp h
    refine Fin.cases ?_ (fun j => ?_) i prior difference
    · intro _ d
      have hh : a < a := d
      exact (lt_irrefl _ hh).elim
    · intro prior difference
      apply lt_iff_first_difference.mpr
      refine ⟨j, ?_, difference⟩
      intro q hq
      apply Fin.ext
      exact congrArg (fun z : Fin (v + 1) => z.val) (prior q.succ (Fin.succ_lt_succ_iff.mpr hq))
  · intro h
    obtain ⟨i, prior, difference⟩ := lt_iff_first_difference.mp h
    apply lt_iff_first_difference.mpr
    refine ⟨i.succ, ?_, difference⟩
    intro j
    refine Fin.cases (fun _ => rfl) (fun q hq => ?_) j
    apply Fin.ext
    exact congrArg (fun z : Fin (a.val + 1) => z.val) (prior q (Fin.succ_lt_succ_iff.mp hq))

end Monomial

/-- Finite hockey-stick identity for the complete smaller top groups. -/
theorem sum_topGroups (a k : ℕ) :
    (∑ i : Fin a, (i.val + k).choose k) = (a + k).choose (k + 1) := by
  induction a with
  | zero => simp [Nat.choose_succ_self]
  | succ a ih =>
    rw [Fin.sum_univ_castSucc, show a + 1 + k = a + k + 1 by omega, Nat.choose_succ_succ']
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, add_comm]

/-- Number of monomials of degree `k` in an alphabet with `v+1` variables. -/
theorem card_monomial (v k : ℕ) :
    Fintype.card (Monomial v k) = (v + k).choose k := by
  induction k generalizing v with
  | zero =>
    let _ : Unique (Monomial v 0) := ⟨⟨emptyMonomial v⟩, eq_emptyMonomial⟩
    simp
  | succ k ih =>
    rw [Fintype.card_congr (splitTop v k), Fintype.card_sigma]
    simp only [ih]
    rw [sum_topGroups, show v + 1 + k = v + (k + 1) by omega]

/-- There are exactly `position w` monomials preceding `w`. -/
theorem card_below {v k : ℕ} (w : Monomial v k) :
    Fintype.card {u : Monomial v k // u < w} = position w := by
  classical
  let E := enumeration v k
  let e : {u : Monomial v k // u < w} ≃ Fin (position w) :=
    { toFun := fun u => ⟨position u.1, E.symm.strictMono u.2⟩
      invFun := fun i =>
        let j : Fin (Fintype.card (Monomial v k)) :=
          ⟨i.val, i.isLt.trans (E.symm w).isLt⟩
        ⟨E j, E.strictMono (show j < E.symm w from i.isLt) |>.trans_eq (E.apply_symm_apply w)⟩
      left_inv := by
        intro u
        apply Subtype.ext
        exact E.apply_symm_apply u.1
      right_inv := by
        intro i
        apply Fin.ext
        let j : Fin (Fintype.card (Monomial v k)) := ⟨i.val, i.isLt.trans (E.symm w).isLt⟩
        change (E.symm (E j)).val = i.val
        rw [E.symm_apply_apply] }
  simpa using Fintype.card_congr e

private theorem prepend_injective {v k : ℕ} (a : Fin (v + 1)) :
    Function.Injective (prepend (k := k) a) := by
  intro u w huv
  apply Monomial.ext
  intro i
  apply Fin.ext
  exact congrArg (fun w : Monomial v (k + 1) => (w.factor i.succ).val) huv

/-- Below a given monomial, either the largest variable is smaller
and the entire corresponding block is available, or it is equal
and the residual tail must be smaller. -/
private noncomputable def belowPrependEquiv {v k : ℕ} (a : Fin (v + 1)) (u : Monomial a.val k) :
    ((Σ b : Fin a.val, Monomial b.val k) ⊕ {t : Monomial a.val k // t < u}) ≃
      {w : Monomial v (k + 1) // w < prepend a u} := by
  let f : ((Σ b : Fin a.val, Monomial b.val k) ⊕ {t : Monomial a.val k // t < u}) →
      {w : Monomial v (k + 1) // w < prepend a u}
    | .inl ⟨b,t⟩ => ⟨prepend (Fin.castLE a.isLt.le b) t, lt_of_top_lt b.isLt⟩
    | .inr ⟨t,ht⟩ => ⟨prepend a t, (prepend_lt_prepend_same a).mpr ht⟩
  apply Equiv.ofBijective f
  constructor
  · intro l r e
    have ev := congrArg Subtype.val e
    rcases l with ⟨b,t⟩ | ⟨t,ht⟩ <;> rcases r with ⟨c,z⟩ | ⟨z,hz⟩
    · have hbc : b = c := Fin.ext
        (congrArg (fun p : Monomial v (k + 1) => p.top.val) ev)
      subst c
      have htz : t = z := prepend_injective (Fin.castLE a.isLt.le b) ev
      subst z
      rfl
    · have hba : b.val = a.val := congrArg (fun p : Monomial v (k + 1) => p.top.val) ev
      exact ((ne_of_lt b.isLt) hba).elim
    · have hac : a.val = c.val := congrArg (fun p : Monomial v (k + 1) => p.top.val) ev
      exact ((ne_of_gt c.isLt) hac).elim
    · have htz : t = z := prepend_injective a ev
      subst z
      rfl
  · rintro ⟨p,hp⟩
    have hle : p.top ≤ a := top_le_of_lt hp
    by_cases hlt : p.top < a
    · refine ⟨.inl ⟨⟨p.top.val, hlt⟩, p.tail⟩, ?_⟩
      apply Subtype.ext
      exact prepend_top_tail p
    · have same : a = p.top := le_antisymm (le_of_not_gt hlt) hle
      subst a
      have ht : p.tail < u := by
        apply (prepend_lt_prepend_same p.top).mp
        rw [prepend_top_tail]
        exact hp
      refine ⟨.inr ⟨p.tail, ht⟩, ?_⟩
      apply Subtype.ext
      exact prepend_top_tail p

/-- First contribution: the entire alphabet below `a`. Second contribution:
the lexicographic position inside the fixed-largest-factor block. -/
theorem position_prepend {v k : ℕ} (a : Fin (v + 1)) (u : Monomial a.val k) :
    position (prepend a u) = (a.val + k).choose (k + 1) + position u := by
  classical
  rw [← card_below (prepend a u), Fintype.card_congr (belowPrependEquiv a u).symm,
    Fintype.card_sum, Fintype.card_sigma, card_below]
  simp only [card_monomial, sum_topGroups]

theorem position_splitTop {v k : ℕ} (w : Monomial v (k + 1)) :
    position w = (w.top.val + k).choose (k + 1) + position w.tail :=
  (congrArg position (prepend_top_tail w).symm).trans (position_prepend w.top w.tail)

/-- The top variable of the missing monomial determines the first greedy
binomial, since its tail position is strictly inside the next block. -/
theorem position_block_interval {v k : ℕ} (w : Monomial v (k + 1)) :
    (w.top.val + k).choose (k + 1) ≤ position w ∧
      position w < (w.top.val + k + 1).choose (k + 1) := by
  have withinBlock : position w.tail < Fintype.card (Monomial w.top.val k) :=
    ((enumeration w.top.val k).symm w.tail).isLt
  rw [card_monomial] at withinBlock
  rw [position_splitTop w, Nat.choose_succ_succ']
  omega

namespace Monomial

/-- Append the least factor recursively by first retaining the top variable. -/
def appendZero : {v k : ℕ} → Monomial v k → Monomial v (k + 1)
  | v, 0, _ => prepend (0 : Fin (v + 1)) (emptyMonomial 0)
  | _, _k+1, w => prepend w.top (appendZero w.tail)

@[simp] theorem factor_appendZero_castSucc {v k : ℕ} (w : Monomial v k) (i : Fin k) :
    (appendZero w).factor i.castSucc = w.factor i := by
  induction k generalizing v with
  | zero => exact i.elim0
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · apply Fin.ext
      have sameIndex : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
      rw [sameIndex, appendZero, factor_prepend_succ_val, ih]
      rfl

@[simp] theorem factor_appendZero_last {v k : ℕ} (w : Monomial v k) :
    (appendZero w).factor (Fin.last k) = 0 := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    apply Fin.ext
    have sameIndex : Fin.last (k + 1) = (Fin.last k).succ := Fin.ext rfl
    rw [sameIndex, appendZero, factor_prepend_succ_val, ih]
    rfl

theorem appendZero_eq_padLeast {v k : ℕ} (w : Monomial v k) :
    appendZero w = padLeast (Nat.le_succ k) w := by
  apply Monomial.ext
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [factor_appendZero_last]
    exact (factor_pad_above (Nat.le_succ k) w 0 (fun _ => Fin.zero_le _)
      (Fin.last k) le_rfl).symm
  · rw [factor_appendZero_castSucc]
    exact (factor_pad_below (Nat.le_succ k) w 0 (fun _ => Fin.zero_le _)
      j.castSucc j.isLt).symm

end Monomial

/-- Raising the greedy binomial, then recursing on its remainder, is exactly
the effect on the rank of adding a least variable. -/
theorem macaulayRaise_position {v k : ℕ} (w : Monomial v k) :
    macaulayRaise k (position w) = position (appendZero w) := by
  induction k generalizing v with
  | zero =>
    have withinBlock : position (emptyMonomial 0) < Fintype.card (Monomial 0 0) :=
      ((enumeration 0 0).symm (emptyMonomial 0)).isLt
    have h0 : position (emptyMonomial 0) = 0 := by
      have h : position (emptyMonomial 0) < 1 := by
        simpa only [card_monomial, Nat.choose_zero_right] using withinBlock
      omega
    rw [macaulayRaise, appendZero, position_prepend (0 : Fin (v + 1)) (emptyMonomial 0)]
    change 0 = (0 + 0).choose (0 + 1) + position (emptyMonomial 0)
    rw [h0]
    rfl
  | succ k ih =>
    obtain ⟨lo, hi⟩ := position_block_interval w
    rw [macaulayRaise_step lo hi, position_splitTop w, Nat.add_sub_cancel_left,
      appendZero, position_prepend, ih]
    rw [Nat.add_assoc]

theorem position_lt_iff {v k : ℕ} {u w : Monomial v k} :
    position u < position w ↔ u < w :=
  (enumeration v k).symm.lt_iff_lt

/-- If the finite alphabet has not been exhausted, the total size of the
complete blocks is the rank of the smallest extension of the first
missing divisor. When exhausted, all terms lie in the lifted blocks. -/
theorem adjacent_blockCapacity_eq_macaulayRaise {v k s : ℕ}
    (hs : s ≤ Fintype.card (Monomial v (k + 1))) :
    blockCapacity (v := v) (Nat.le_succ (k + 1)) s = macaulayRaise (k + 1) s := by
  let h := Nat.le_succ (k + 1)
  rcases hs.lt_or_eq with hs | full
  · let w : Monomial v (k + 1) := enumeration v (k + 1) ⟨s, hs⟩
    have hw : position w = s := by
      change (((enumeration v (k + 1)).symm (enumeration v (k + 1) ⟨s, hs⟩)).val) = s
      rw [OrderIso.symm_apply_apply]
    have blocks : liftedBlocks h (initialPrefix v (k + 1) s) =
        initialPrefix v (k + 2) (position (padLeast h w)) := by
      ext p
      rw [mem_liftedBlocks, mem_initialPrefix, mem_initialPrefix, ← hw,
        position_lt_iff, position_lt_iff, ← not_le, ← not_le, padLeast_le_iff]
    change (liftedBlocks h (initialPrefix v (k + 1) s)).card =
      macaulayRaise (k + 1) s
    have hb : position (padLeast h w) ≤ Fintype.card (Monomial v (k + 2)) :=
      ((enumeration v (k + 2)).symm (padLeast h w)).isLt.le
    rw [blocks, card_initialPrefix hb, ← appendZero_eq_padLeast, ← macaulayRaise_position, hw]
  · have prefixFull : initialPrefix v (k + 1) s = Finset.univ := by
      ext w
      rw [mem_initialPrefix, full]
      simp only [Finset.mem_univ, iff_true]
      exact ((enumeration v (k + 1)).symm w).isLt
    change (liftedBlocks h (initialPrefix v (k + 1) s)).card = macaulayRaise (k + 1) s
    rw [prefixFull, show liftedBlocks h (Finset.univ : Finset (Monomial v (k + 1))) =
      Finset.univ from by ext p; simp [mem_liftedBlocks], Finset.card_univ, full,
      card_monomial, card_monomial]
    rw [show v + (k + 1) = (v + 1) + k by omega, macaulayRaise_choose]
    congr 1
    omega

/-- Numerically, the adjacent shadow has the least size whose Macaulay
raising can accommodate all of the original terms. No growth theorem
for an arbitrary family is used. -/
theorem adjacent_shadow_isLeast_macaulay {v k M : ℕ}
    (hM : M ≤ Fintype.card (Monomial v (k + 2))) :
    IsLeast {s : ℕ | M ≤ macaulayRaise (k + 1) s}
      (lowerShadowFinset (k + 1) (initialPrefix v (k + 2) M)).card := by
  let q := (lowerShadowFinset (k + 1) (initialPrefix v (k + 2) M)).card
  have withinAlphabet : q ≤ Fintype.card (Monomial v (k + 1)) := Finset.card_le_univ _
  have actual := shadow_initialPrefix_card_isLeast (Nat.le_succ (k + 1)) hM
  have hq : M ≤ blockCapacity (v := v) (Nat.le_succ (k + 1)) q := actual.1
  refine ⟨?_, ?_⟩
  · change M ≤ macaulayRaise (k + 1) q
    rw [← adjacent_blockCapacity_eq_macaulayRaise withinAlphabet]
    exact hq
  · intro s hs
    by_cases inAlphabet : s ≤ Fintype.card (Monomial v (k + 1))
    · have hcap : M ≤ blockCapacity (v := v) (Nat.le_succ (k + 1)) s := by
        rw [adjacent_blockCapacity_eq_macaulayRaise inAlphabet]
        exact hs
      exact actual.2 hcap
    · exact withinAlphabet.trans (le_of_not_ge inAlphabet)

/-- Successive y-padding is the same as padding directly to the final degree. -/
theorem Monomial.padLeast_trans {v r s D : ℕ} (hrs : r ≤ s) (hsD : s ≤ D) (p : Monomial v r) :
    padLeast hsD (padLeast hrs p) = padLeast (hrs.trans hsD) p := by
  apply Monomial.ext
  intro i
  by_cases hs : i.val < s
  · rw [padLeast, factor_pad_below hsD _ _ _ i hs]
    by_cases hr : i.val < r
    · rw [padLeast, factor_pad_below hrs _ _ _ ⟨i.val, hs⟩ hr]
      exact (factor_pad_below (hrs.trans hsD) p 0 (fun _ => Fin.zero_le _) i hr).symm
    · rw [padLeast, factor_pad_above hrs _ _ _ ⟨i.val, hs⟩ (le_of_not_gt hr)]
      exact (factor_pad_above (hrs.trans hsD) p 0 (fun _ => Fin.zero_le _) i
        (le_of_not_gt hr)).symm
  · rw [padLeast, factor_pad_above hsD _ _ _ i (le_of_not_gt hs)]
    exact (factor_pad_above (hrs.trans hsD) p 0 (fun _ => Fin.zero_le _) i
      (hrs.trans (le_of_not_gt hs))).symm

/-- Nested shadows of a colex prefix are computed by composing y-padding. -/
theorem lowerShadowFinset_trans {v r s D : ℕ} (hrs : r ≤ s) (hsD : s ≤ D)
    {A : Finset (Monomial v D)} (hA : IsLowerSet (A : Set (Monomial v D))) :
    lowerShadowFinset r (lowerShadowFinset s A) = lowerShadowFinset r A := by
  ext p
  have hInner := lowerShadowFinset_lower hsD hA
  rw [mem_lowerShadowFinset (lowerShadowFinset s A) p, mem_lowerShadow_iff_padLeast_mem hrs hInner]
  change padLeast hrs p ∈ lowerShadowFinset s A ↔ p ∈ lowerShadowFinset r A
  rw [mem_lowerShadowFinset A (padLeast hrs p), mem_lowerShadowFinset A p,
    mem_lowerShadow_iff_padLeast_mem hsD hA,
    mem_lowerShadow_iff_padLeast_mem (hrs.trans hsD) hA, padLeast_trans]

/-- Every finite lower segment is the prefix of its own cardinality. -/
theorem lowerFinset_eq_initialPrefix {v k : ℕ} {A : Finset (Monomial v k)}
    (hA : IsLowerSet (A : Set (Monomial v k))) : A = initialPrefix v k A.card := by
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    have lengthOK : position a + 1 ≤ Fintype.card (Monomial v k) :=
      ((enumeration v k).symm a).isLt
    have prefixInside : initialPrefix v k (position a + 1) ⊆ A := by
      intro b hb
      have rankOrd : position b ≤ position a := Nat.le_of_lt_succ ((mem_initialPrefix b).mp hb)
      exact hA ((enumeration v k).symm.le_iff_le.mp rankOrd) ha
    have rankBeforeCard : position a + 1 ≤ A.card := by
      rw [← card_initialPrefix lengthOK]
      exact Finset.card_le_card prefixInside
    exact (mem_initialPrefix a).mpr rankBeforeCard
  · rw [card_initialPrefix (Finset.card_le_univ A)]

/-- Section 2, equation (2), for colex prefixes over any finite alphabet.
For any positive shadow degree `k+1 < D`, the shadow size is the least
`s` for which greedy Macaulay raising reaches the next shadow size. -/
theorem shadow_initialPrefix_isLeast_macaulay {v k D M : ℕ} (h : k + 2 ≤ D) :
    IsLeast {s : ℕ | (lowerShadowFinset (k + 2) (initialPrefix v D M)).card ≤ macaulayRaise (k + 1) s}
      (lowerShadowFinset (k + 1) (initialPrefix v D M)).card := by
  let A := initialPrefix v D M
  let B := lowerShadowFinset (k + 2) A
  have hA := initialPrefix_lower v D M
  have hB := lowerShadowFinset_lower h hA
  have pref : B = initialPrefix v (k + 2) B.card := lowerFinset_eq_initialPrefix hB
  have step := adjacent_shadow_isLeast_macaulay (k := k) (v := v) (M := B.card)
    (Finset.card_le_univ B)
  rw [← pref] at step
  rw [show lowerShadowFinset (k + 1) B = lowerShadowFinset (k + 1) A from
    lowerShadowFinset_trans (Nat.le_succ (k + 1)) h hA] at step
  exact step

/-- Seven degree-two monomials fit in exactly eleven adjacent-degree slots:
`7 = choose 4 2 + choose 1 1` raises to `choose 5 3 + choose 2 2`. -/
theorem macaulayRaise_two_seven : macaulayRaise 2 7 = 11 := by
  have lower : (3 + 1).choose (1 + 1) ≤ 7 := by decide
  have upper : 7 < (3 + 1 + 1).choose (1 + 1) := by decide
  rw [macaulayRaise_step lower upper, macaulayRaise_one]
  decide

end KiwiLean.R401.ColexShadow
