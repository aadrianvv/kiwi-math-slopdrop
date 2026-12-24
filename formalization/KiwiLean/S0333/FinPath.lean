import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


namespace KiwiLean.S0333

open scoped BigOperators

noncomputable section

open scoped Classical

universe u

variable {V : Type u}

inductive FinPath (V : Type u) : V → ℕ → Type u where
  | nil (x : V) : FinPath V x 0
  | cons {n : ℕ} (x y : V) (xs : FinPath V y n) : FinPath V x (n + 1)

namespace FinPath


def consEquiv (x : V) (n : ℕ) : (Σ y, FinPath V y n) ≃ FinPath V x (n + 1) where
  toFun z := .cons x z.1 z.2
  invFun
    | .cons _ y xs => ⟨y, xs⟩
  left_inv z := by
    rcases z with ⟨y, xs⟩
    rfl
  right_inv path := by
    cases path with
    | cons x y xs => rfl

instance (n : ℕ) (x : V) [Fintype V] : Fintype (FinPath V x n) := by
  induction n generalizing x with
  | zero =>
      exact ⟨{.nil x}, by intro path; cases path; simp⟩
  | succ n ih =>
      haveI : ∀ y, Fintype (FinPath V y n) := fun y => ih y
      exact Fintype.ofEquiv _ (consEquiv x n)

instance (n : ℕ) (x : V) [DecidableEq V] : DecidableEq (FinPath V x n) := by
  induction n generalizing x with
  | zero =>
      intro a b
      cases a
      cases b
      exact isTrue rfl
  | succ n ih =>
      haveI : ∀ y, DecidableEq (FinPath V y n) := fun y => ih y
      exact Equiv.decidableEq (consEquiv x n).symm

instance (x : V) : Unique (FinPath V x 0) where
  default := .nil x
  uniq path := by cases path; rfl

def mass (P : V → V → ℝ) {n : ℕ} {x : V} : FinPath V x n → ℝ
  | .nil _ => 1
  | .cons x y xs => P x y * mass P xs

@[simp] lemma mass_nil (P : V → V → ℝ) (x : V) : mass P (.nil x) = 1 := by rfl

@[simp] lemma mass_cons (P : V → V → ℝ) {n : ℕ} (x y : V) (xs : FinPath V y n) :
    mass P (.cons x y xs) = P x y * mass P xs := by rfl

lemma mass_nonneg {P : V → V → ℝ} (hP : ∀ x y, 0 ≤ P x y)
    {n : ℕ} {x : V} (xs : FinPath V x n) : 0 ≤ mass P xs := by
  induction xs with
  | nil => simp
  | cons x y xs ih => exact mul_nonneg (hP x y) ih

theorem sum_mass [Fintype V] {P : V → V → ℝ} (hP : ∀ x, ∑ y, P x y = 1)
    (x : V) (n : ℕ) : ∑ xs : FinPath V x n, mass P xs = 1 := by
  induction n generalizing x with
  | zero => rw [Fintype.sum_unique]; rfl
  | succ n ih =>
      rw [← Equiv.sum_comp (consEquiv x n) (mass P), Fintype.sum_sigma]
      simp only [consEquiv, Equiv.coe_fn_mk, mass_cons]
      simp_rw [← Finset.mul_sum]
      simp_rw [ih]
      simp [hP]

def Hits (A : V → Prop) {n : ℕ} {x : V} : FinPath V x n → Prop
  | .nil x => A x
  | .cons x y xs => A x ∨ Hits A xs

def HitBefore (A B : V → Prop) {n : ℕ} {x : V} : FinPath V x n → Prop
  | .nil x => A x ∧ ¬ B x
  | .cons x y xs => (A x ∧ ¬ B x) ∨ (¬ A x ∧ ¬ B x ∧ HitBefore A B xs)

def eventProb [Fintype V] (P : V → V → ℝ) {n : ℕ} {x : V}
    (E : FinPath V x n → Prop) : ℝ := by
  classical
  exact ∑ xs, if E xs then mass P xs else 0

def hitProb [Fintype V] (P : V → V → ℝ) (A : V → Prop) (x : V) (n : ℕ) : ℝ :=
  eventProb P (n := n) (x := x) (Hits A (n := n) (x := x))

def hitBeforeProb [Fintype V] (P : V → V → ℝ) (A B : V → Prop) (x : V) (n : ℕ) : ℝ :=
  eventProb P (n := n) (x := x) (HitBefore A B (n := n) (x := x))

lemma eventProb_nonneg [Fintype V] {P : V → V → ℝ} (hP : ∀ x y, 0 ≤ P x y)
    {n : ℕ} {x : V} (E : FinPath V x n → Prop) :
    0 ≤ eventProb P E := by
  classical
  apply Finset.sum_nonneg
  intro xs _
  split <;> simp [mass_nonneg hP]

lemma eventProb_le_one [Fintype V] {P : V → V → ℝ}
    (hP0 : ∀ x y, 0 ≤ P x y) (hP1 : ∀ x, ∑ y, P x y = 1)
    {n : ℕ} {x : V} (E : FinPath V x n → Prop) :
    eventProb P E ≤ 1 := by
  classical
  calc
    eventProb P E ≤ ∑ xs : FinPath V x n, mass P xs := by
      apply Finset.sum_le_sum
      intro xs _
      split <;> simp [mass_nonneg hP0]
    _ = 1 := sum_mass hP1 x n

lemma eventProb_cons [Fintype V] (P : V → V → ℝ) {n : ℕ} {x : V}
    (E : FinPath V x (n + 1) → Prop) :
    eventProb P E = ∑ y, ∑ xs : FinPath V y n,
      if E (.cons x y xs) then P x y * mass P xs else 0 := by
  classical
  unfold eventProb
  rw [← Equiv.sum_comp (consEquiv x n)
    (fun path => if E path then mass P path else 0), Fintype.sum_sigma]
  rfl

@[simp] lemma hitProb_zero [Fintype V] (P : V → V → ℝ) (A : V → Prop) (x : V) :
    hitProb P A x 0 = if A x then 1 else 0 := by
  classical
  unfold hitProb eventProb
  rw [Fintype.sum_unique]
  change (if Hits A (.nil x) then mass P (.nil x) else 0) = _
  simp [Hits]

@[simp] lemma hitBeforeProb_zero [Fintype V] (P : V → V → ℝ) (A B : V → Prop) (x : V) :
    hitBeforeProb P A B x 0 = if A x ∧ ¬ B x then 1 else 0 := by
  classical
  unfold hitBeforeProb eventProb
  rw [Fintype.sum_unique]
  change (if HitBefore A B (.nil x) then mass P (.nil x) else 0) = _
  simp [HitBefore]

lemma hitProb_succ [Fintype V] {P : V → V → ℝ} (hP : ∀ x, ∑ y, P x y = 1)
    (A : V → Prop) (x : V) (n : ℕ) :
    hitProb P A x (n + 1) = if A x then 1 else ∑ y, P x y * hitProb P A y n := by
  classical
  rw [show hitProb P A x (n + 1) = eventProb P (Hits A) from rfl, eventProb_cons]
  simp only [hitProb, eventProb]
  by_cases hA : A x
  · rw [ite_eq_left hA]
    simp only [Hits, hA, true_or, ite_true]
    simp_rw [← Finset.mul_sum]
    simp_rw [sum_mass hP]
    simpa using hP x
  · rw [ite_eq_right hA]
    simp only [Hits, hA, false_or]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro xs _
    by_cases h : Hits A xs <;> simp [h]

lemma hitBeforeProb_succ [Fintype V] {P : V → V → ℝ} (hP : ∀ x, ∑ y, P x y = 1)
    (A B : V → Prop) (x : V) (n : ℕ) :
    hitBeforeProb P A B x (n + 1) =
      if A x ∧ ¬ B x then 1
      else if ¬ A x ∧ ¬ B x then ∑ y, P x y * hitBeforeProb P A B y n
      else 0 := by
  classical
  rw [show hitBeforeProb P A B x (n + 1) = eventProb P (HitBefore A B) from rfl,
    eventProb_cons]
  simp only [hitBeforeProb, eventProb]
  by_cases hA : A x
  · by_cases hB : B x
    · simp [HitBefore, hA, hB]
    · rw [ite_eq_left (show A x ∧ ¬ B x from ⟨hA, hB⟩)]
      have hEvent (y : V) (xs : FinPath V y n) :
          HitBefore A B (.cons x y xs) = True := by
        simp [HitBefore, hA, hB]
      simp_rw [hEvent, ite_true]
      simp_rw [← Finset.mul_sum]
      simp_rw [sum_mass hP]
      simpa using hP x
  · by_cases hB : B x
    · simp [HitBefore, hA, hB]
    · rw [ite_eq_right (show ¬ (A x ∧ ¬ B x) by simp [hA]),
        ite_eq_left (show ¬ A x ∧ ¬ B x from ⟨hA, hB⟩)]
      have hEvent (y : V) (xs : FinPath V y n) :
          HitBefore A B (.cons x y xs) = HitBefore A B xs := by
        simp [HitBefore, hA, hB]
      simp_rw [hEvent]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro xs _
      by_cases h : HitBefore A B xs <;> simp [h]

lemma hitProb_nonneg [Fintype V] {P : V → V → ℝ} (hP : ∀ x y, 0 ≤ P x y)
    (A : V → Prop) (x : V) (n : ℕ) : 0 ≤ hitProb P A x n := by
  classical
  exact eventProb_nonneg hP (Hits A)

lemma hitProb_le_one [Fintype V] {P : V → V → ℝ}
    (hP0 : ∀ x y, 0 ≤ P x y) (hP1 : ∀ x, ∑ y, P x y = 1)
    (A : V → Prop) (x : V) (n : ℕ) : hitProb P A x n ≤ 1 := by
  classical
  exact eventProb_le_one hP0 hP1 (Hits A)

lemma hitBeforeProb_nonneg [Fintype V] {P : V → V → ℝ} (hP : ∀ x y, 0 ≤ P x y)
    (A B : V → Prop) (x : V) (n : ℕ) : 0 ≤ hitBeforeProb P A B x n := by
  classical
  exact eventProb_nonneg hP (HitBefore A B)

lemma hitBeforeProb_le_one [Fintype V] {P : V → V → ℝ}
    (hP0 : ∀ x y, 0 ≤ P x y) (hP1 : ∀ x, ∑ y, P x y = 1)
    (A B : V → Prop) (x : V) (n : ℕ) : hitBeforeProb P A B x n ≤ 1 := by
  classical
  exact eventProb_le_one hP0 hP1 (HitBefore A B)

lemma hitProb_step [Fintype V] {P : V → V → ℝ}
    (hP0 : ∀ x y, 0 ≤ P x y) (hP1 : ∀ x, ∑ y, P x y = 1)
    (A : V → Prop) (x : V) (n : ℕ) :
    hitProb P A x n ≤ hitProb P A x (n + 1) := by
  classical
  induction n generalizing x with
  | zero =>
      by_cases hA : A x
      · simp [hA, hitProb_succ hP1]
      · rw [hitProb_zero, hitProb_succ hP1, ite_eq_right hA, ite_eq_right hA]
        exact Finset.sum_nonneg fun y _ => mul_nonneg (hP0 x y) (hitProb_nonneg hP0 A y 0)
  | succ n ih =>
      rw [hitProb_succ hP1, hitProb_succ hP1]
      by_cases hA : A x
      · simp [hA]
      · simp only [hA, ↓reduceIte]
        apply Finset.sum_le_sum
        intro y _
        exact mul_le_mul_of_nonneg_left (ih y) (hP0 x y)

lemma hitProb_monotone [Fintype V] {P : V → V → ℝ}
    (hP0 : ∀ x y, 0 ≤ P x y) (hP1 : ∀ x, ∑ y, P x y = 1)
    (A : V → Prop) (x : V) : Monotone (hitProb P A x) :=
  monotone_nat_of_le_succ (hitProb_step hP0 hP1 A x)

end FinPath

end

end KiwiLean.S0333
