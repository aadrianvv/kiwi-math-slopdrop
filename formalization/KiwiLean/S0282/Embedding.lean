module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace KiwiLean.S0282

open scoped BigOperators

noncomputable section

def base (m : ℕ) : ℕ := 8 * m + 1

def bound (m : ℕ) : ℤ := 4 * (m : ℤ)

def digit (m : ℕ) (x : Fin d → ℤ) (j : Fin d) : ℕ := (x j + bound m).toNat

def embed (m : ℕ) (x : Fin d → ℤ) : ℤ := ∑ j, x j * (base m : ℤ) ^ j.val

def InBox (m : ℕ) (x : Fin d → ℤ) : Prop := ∀ j, |x j| ≤ bound m

theorem digit_cast {m : ℕ} {x : Fin d → ℤ} (hx : InBox m x) (j : Fin d) :
    (digit m x j : ℤ) = x j + bound m := by
  apply Int.toNat_of_nonneg
  have h := (abs_le.mp (hx j)).1
  unfold bound at h ⊢
  linarith

theorem digit_lt_base {m : ℕ} {x : Fin d → ℤ} (hx : InBox m x) (j : Fin d) :
    digit m x j < base m := by
  have h := (abs_le.mp (hx j)).2
  have hcast := digit_cast hx j
  have hlt : x j + bound m < (base m : ℤ) := by
    unfold bound at h
    unfold bound base
    push_cast
    linarith
  have hlt' : (digit m x j : ℤ) < (base m : ℤ) := by rwa [hcast]
  exact_mod_cast hlt'

theorem ofDigits_digit_eq {d : ℕ} {m : ℕ} {x : Fin d → ℤ} (hx : InBox m x) :
    ((Nat.ofDigits (base m) (List.ofFn (digit m x)) : ℕ) : ℤ) =
      ∑ j, (x j + bound m) * (base m : ℤ) ^ j.val := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hxtail : InBox m (fun j : Fin d => x j.succ) := fun j => hx j.succ
    have ih' := ih hxtail
    rw [List.ofFn_succ, Nat.ofDigits_cons]
    simp only [Nat.cast_add, Nat.cast_mul]
    rw [Fin.sum_univ_succ]
    rw [digit_cast hx 0]
    unfold digit at ih' ⊢
    rw [ih']
    simp only [Fin.val_succ, Fin.val_zero, pow_succ, pow_zero, mul_one]
    simp only [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem embed_eq_ofDigits_sub {m : ℕ} {x : Fin d → ℤ} (hx : InBox m x) :
    embed m x = ((Nat.ofDigits (base m) (List.ofFn (digit m x)) : ℕ) : ℤ) -
      ∑ j : Fin d, bound m * (base m : ℤ) ^ j.val := by
  rw [ofDigits_digit_eq hx]
  unfold embed
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem embed_injective {m : ℕ} (hm : 0 < m) {x y : Fin d → ℤ}
    (hx : InBox m x) (hy : InBox m y) (h : embed m x = embed m y) : x = y := by
  have hbase : 1 < base m := by unfold base; omega
  rw [embed_eq_ofDigits_sub hx, embed_eq_ofDigits_sub hy] at h
  have hdigZ : ((Nat.ofDigits (base m) (List.ofFn (digit m x)) : ℕ) : ℤ) =
      ((Nat.ofDigits (base m) (List.ofFn (digit m y)) : ℕ) : ℤ) := by linarith
  have hdig : Nat.ofDigits (base m) (List.ofFn (digit m x)) =
      Nat.ofDigits (base m) (List.ofFn (digit m y)) := by exact_mod_cast hdigZ
  have hlist : List.ofFn (digit m x) = List.ofFn (digit m y) := by
    apply Nat.ofDigits_inj_of_len_eq hbase (by simp)
    · intro l hl
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      exact digit_lt_base hx j
    · intro l hl
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      exact digit_lt_base hy j
    · exact hdig
  have hd : digit m x = digit m y := List.ofFn_inj.mp hlist
  funext j
  have hdj := congrFun hd j
  have hdjZ : (digit m x j : ℤ) = (digit m y j : ℤ) := by exact_mod_cast hdj
  rw [digit_cast hx j, digit_cast hy j] at hdjZ
  linarith

theorem embed_add (m : ℕ) (x y : Fin d → ℤ) :
    embed m (x + y) = embed m x + embed m y := by
  unfold embed
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem embed_two_smul (m : ℕ) (x : Fin d → ℤ) :
    embed m ((2 : ℤ) • x) = 2 * embed m x := by
  unfold embed
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem threeAP_of_embed_eq {m : ℕ} (hm : 0 < m) {x z u : Fin d → ℤ}
    (hxz : InBox m (x + z)) (hu : InBox m ((2 : ℤ) • u))
    (h : embed m x + embed m z = 2 * embed m u) :
    x + z = (2 : ℤ) • u := by
  apply embed_injective hm hxz hu
  rw [embed_add, embed_two_smul]
  exact h

theorem embed_eq_of_threeAP {m : ℕ} {x z u : Fin d → ℤ}
    (h : x + z = (2 : ℤ) • u) :
    embed m x + embed m z = 2 * embed m u := by
  rw [← embed_add, ← embed_two_smul, h]

end

end KiwiLean.S0282
