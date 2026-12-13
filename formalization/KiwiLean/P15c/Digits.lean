module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! First differences and half-open intervals of truncated strings (§3). -/
@[expose] public section
namespace KiwiLean.P15c
open Finset
noncomputable section

variable {q : ℕ}

/-- Value of the first m digits, with positions numbered from one. -/
def trunc (x : ℕ → Fin q) (m : ℕ) : ℝ :=
  ∑ r ∈ Ico 1 (m+1), (x r).val / (q:ℝ)^r

lemma trunc_mono (x : ℕ → Fin q) {a b : ℕ} (h : a ≤ b) : trunc x a ≤ trunc x b := by
  refine sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (Nat.succ_le_succ h)) ?_
  intro r _ _
  positivity

lemma trunc_nonneg (x : ℕ → Fin q) (m : ℕ) : 0 ≤ trunc x m :=
  sum_nonneg fun _ _ ↦ by positivity

lemma trunc_succ (x : ℕ → Fin q) (m : ℕ) :
    trunc x (m+1) = trunc x m + (x (m+1)).val / (q:ℝ)^(m+1) :=
  sum_Ico_succ_top (by omega) _

variable [NeZero q]

lemma trunc_tail (x : ℕ → Fin q) {a m : ℕ} (h : a ≤ m) :
    trunc x m + 1/(q:ℝ)^m ≤ trunc x a + 1/(q:ℝ)^a := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [trunc_succ, add_assoc, ← add_div, pow_succ]
    refine le_trans (add_le_add le_rfl ?_) ih
    have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
    have hv : ((x (k+1)).val : ℝ) + 1 ≤ q := by exact_mod_cast (x (k+1)).isLt
    field_simp
    exact hv

lemma trunc_lt_one (x : ℕ → Fin q) (m : ℕ) : trunc x m < 1 := by
  have h := trunc_tail x (a := 0) (Nat.zero_le m)
  rw [show trunc x 0 = 0 by simp [trunc], pow_zero] at h
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  linarith only [h, show (0:ℝ) < 1/(q:ℝ)^m by positivity]

/-- The first strict comparison of two digit words. -/
def firstLess (x y : ℕ → Fin q) (r : ℕ) : Prop :=
  (∀ i ∈ Ico 1 r, x i = y i) ∧ x r < y r

private lemma firstLess_lt {x y : ℕ → Fin q} {r a b : ℕ} (hr : 1 ≤ r)
    (hra : r ≤ a) (hrb : r ≤ b) (hd : firstLess x y r) : trunc x a < trunc y b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have he : trunc x k = trunc y k := by
    refine sum_congr rfl fun i hi ↦ ?_
    rw [hd.1 i hi]
  have hv : ((x (k+1)).val : ℝ) + 1 ≤ (y (k+1)).val := by
    exact_mod_cast (show (x (k+1)).val + 1 ≤ (y (k+1)).val from hd.2)
  have hw := div_le_div_of_nonneg_right hv (by positivity : 0 ≤ (q:ℝ)^(k+1))
  rw [add_div] at hw
  have ht := trunc_tail x hra
  rw [trunc_succ, he, Nat.succ_eq_add_one] at ht
  refine lt_of_lt_of_le ?_ (trunc_mono y hrb)
  rw [trunc_succ]
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  linarith only [ht, hw, show (0:ℝ) < 1/(q:ℝ)^a by positivity]

private lemma exists_firstLess {x y : ℕ → Fin q} {k m : ℕ} (hkm : k ≤ m)
    (h : trunc x m < trunc y k) : ∃ r ∈ Ico 1 (k+1), firstLess x y r := by
  classical
  have hne : ∃ r ∈ Ico 1 (k+1), x r ≠ y r := by
    by_contra! hEq
    have he : trunc x k = trunc y k := by
      refine sum_congr rfl fun i hi ↦ ?_
      rw [hEq i hi]
    exact h.not_ge (he ▸ trunc_mono x hkm)
  let r := Nat.find hne
  obtain ⟨hr, hne'⟩ := Nat.find_spec hne
  have hp : ∀ i ∈ Ico 1 r, x i = y i := by
    intro i hi
    obtain ⟨hi, hlt⟩ := mem_Ico.mp hi
    exact by_contra fun hne' ↦ Nat.find_min hne hlt
      ⟨mem_Ico.mpr ⟨hi, hlt.trans (mem_Ico.mp hr).2⟩, hne'⟩
  refine ⟨r, hr, hp, ?_⟩
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · exact hlt
  · obtain ⟨hl,hu⟩ := mem_Ico.mp hr
    exact (h.asymm (firstLess_lt hl (Nat.le_of_lt_succ hu) ((Nat.le_of_lt_succ hu).trans hkm)
      ⟨fun i hi ↦ (hp i hi).symm, hgt⟩)).elim

open scoped Classical in
lemma trunc_lt_sum (x y : ℕ → Fin q) {k m : ℕ} (hkm : k ≤ m) :
    (if trunc x m < trunc y k then (1:ℝ) else 0) =
      ∑ r ∈ Ico 1 (k+1), if firstLess x y r then (1:ℝ) else 0 := by
  by_cases h : trunc x m < trunc y k
  · obtain ⟨r, hr, hd⟩ := exists_firstLess hkm h
    rw [ite_eq_left h, sum_eq_single_of_mem r hr, ite_eq_left hd]
    intro i hi hir
    refine ite_eq_right fun h' ↦ ?_
    rcases lt_or_gt_of_ne hir with hlt | hgt
    · exact h'.2.ne (hd.1 i (mem_Ico.mpr ⟨(mem_Ico.mp hi).1, hlt⟩))
    · exact hd.2.ne (h'.1 r (mem_Ico.mpr ⟨(mem_Ico.mp hr).1, hgt⟩))
  · rw [ite_eq_right h]
    symm
    refine sum_eq_zero fun r hr ↦ ite_eq_right ?_
    obtain ⟨hl,hu⟩ := mem_Ico.mp hr
    exact fun hd ↦ h (firstLess_lt hl ((Nat.le_of_lt_succ hu).trans hkm) (Nat.le_of_lt_succ hu) hd)

open scoped Classical in
/-- Each point in the interval first differs at a unique position in this block. -/
lemma trunc_interval_sum (x y : ℕ → Fin q) {a L m : ℕ}
    (ha : 1 ≤ a) (hm : a+L ≤ m+1) :
    (if trunc y (a-1) ≤ trunc x m ∧ trunc x m < trunc y (a+L-1) then (1:ℝ) else 0) =
      ∑ r ∈ Ico a (a+L), if firstLess x y r then (1:ℝ) else 0 := by
  have he := trunc_lt_sum x y (show a-1 ≤ m by omega)
  have he' := trunc_lt_sum x y (show a+L-1 ≤ m by omega)
  rw [Nat.sub_add_cancel ha] at he
  rw [Nat.sub_add_cancel (by omega : 1 ≤ a+L)] at he'
  rw [← sum_Ico_consecutive _ ha (Nat.le_add_right a L), ← he] at he'
  have hle := trunc_mono y (show a-1 ≤ a+L-1 by omega)
  split_ifs at he' ⊢ <;> first | linarith | grind

omit [NeZero q] in
lemma trunc_interval_length (y : ℕ → Fin q) {a : ℕ} (ha : 1 ≤ a) (L : ℕ) :
    trunc y (a+L-1) - trunc y (a-1) =
      ∑ r ∈ Ico a (a+L), (y r).val / (q:ℝ)^r := by
  unfold trunc
  rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel (by omega : 1 ≤ a+L),
    ← sum_Ico_consecutive _ ha (Nat.le_add_right a L), add_sub_cancel_left]

end
end KiwiLean.P15c
