module

public import KiwiLean.AuditC3Probability
public import KiwiLean.AuditC3Chosen
public import KiwiLean.AuditC3Sum
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact evaluation of the split comparison model for one graph vertex. -/

@[expose] public section
namespace KiwiLean.AuditC3

open Finset

/-- Average of a constant multiple. -/
theorem bernoulliAvg_mul_const {α : Type*} [Fintype α] (x c : ℝ)
    (f : (α → Bool) → ℝ) :
    bernoulliAvg x (fun w => f w * c) = bernoulliAvg x f * c := by
  classical
  simp only [bernoulliAvg, sum_mul, mul_assoc]

theorem bernoulliAvg_const_mul {α : Type*} [Fintype α] (x c : ℝ)
    (f : (α → Bool) → ℝ) :
    bernoulliAvg x (fun w => c * f w) = c * bernoulliAvg x f := by
  simpa only [mul_comm c] using bernoulliAvg_mul_const x c f

theorem bernoulliProb_congr {α : Type*} [Fintype α] (x : ℝ)
    {E F : (α → Bool) → Prop} (h : ∀ w, E w ↔ F w) :
    bernoulliProb x E = bernoulliProb x F := by
  unfold bernoulliProb
  congr 1
  funext w
  rw [propext (h w)]

theorem bernoulliProb_eq_sum {α : Type*} [Fintype α] [DecidableEq α] (x : ℝ)
    (E : (α → Bool) → Prop) [DecidablePred E] :
    bernoulliProb x E = ∑ w, if E w then bernoulliWeight x w else 0 := by
  unfold bernoulliProb bernoulliAvg
  apply sum_congr (by ext; simp)
  intro w _
  by_cases h : E w <;> simp [eventValue, h]

/-- All coordinates take the prescribed common value with the product probability. -/
theorem bernoulliProb_all_eq {α : Type*} [Fintype α] (x : ℝ) (b : Bool) :
    bernoulliProb x (fun w : α → Bool => ∀ a, w a = b) =
      (if b then x else 1-x)^(Fintype.card α) := by
  classical
  unfold bernoulliProb bernoulliAvg
  rw [sum_eq_single (fun _ => b)]
  · simp [bernoulliWeight, eventValue]
  · intro w _ hne
    have h : ¬∀ a, w a = b := fun hw => hne (funext hw)
    simp [eventValue, h]
  · simp

/-- One comparison has success probability x independently of the unused coordinates. -/
theorem bernoulliProb_coord {α : Type*} [Fintype α] (x : ℝ) (a : α) :
    bernoulliProb x (fun w => w a = true) = x := by
  classical
  let e := Equiv.sumCompl (· = a)
  have _ : Unique {i : α // i = a} :=
    ⟨⟨⟨a, rfl⟩⟩, fun i => Subtype.ext i.prop⟩
  have h (w : {i : α // i = a} → Bool) :
      w ⟨a,rfl⟩ = true ↔ ∀ i, w i = true := by
    refine ⟨fun hw i => ?_, fun hw => hw _⟩
    rw [show i = ⟨a,rfl⟩ from Subtype.ext i.prop]
    exact hw
  have he : e.symm a = Sum.inl ⟨a,rfl⟩ :=
    Equiv.sumCompl_symm_apply_of_pos (p := fun i : α => i = a) rfl
  unfold bernoulliProb
  rw [← bernoulliAvg_reindex x e.symm, bernoulliAvg_sum]
  simp only [Function.comp_apply, he, Sum.elim_inl, bernoulliAvg_const]
  change bernoulliProb x (fun w : {i : α // i = a} → Bool => w ⟨a,rfl⟩ = true) = x
  rw [bernoulliProb_congr x h, bernoulliProb_all_eq, Fintype.card_unique, pow_one]
  rfl

theorem bernoulliProb_not {α : Type*} [Fintype α] (x : ℝ) (E : (α → Bool) → Prop) :
    bernoulliProb x (fun w => ¬E w) = 1-bernoulliProb x E := by
  have h (w : α → Bool) : eventValue (¬E w) + eventValue (E w) = 1 := by
    by_cases he : E w <;> simp [eventValue, he]
  have hh := bernoulliAvg_add x (fun w => eventValue (¬E w)) (fun w => eventValue (E w))
  simp_rw [h, bernoulliAvg_const] at hh
  unfold bernoulliProb
  linarith only [hh]

theorem bernoulliProb_and_not_of_imp {α : Type*} [Fintype α] (x : ℝ)
    (E F : (α → Bool) → Prop) (hEF : ∀ w, E w → F w) :
    bernoulliProb x (fun w => F w ∧ ¬E w) = bernoulliProb x F-bernoulliProb x E := by
  have h (w : α → Bool) : eventValue (F w ∧ ¬E w) + eventValue (E w) = eventValue (F w) := by
    by_cases he : E w
    · simp [eventValue, he, hEF w he]
    · by_cases hf : F w <;> simp [eventValue, he, hf]
  have hh := bernoulliAvg_add x (fun w => eventValue (F w ∧ ¬E w)) (fun w => eventValue (E w))
  simp_rw [h] at hh
  unfold bernoulliProb
  linarith only [hh]

theorem bernoulliProb_and_sum {α β : Type*} [Fintype α] [Fintype β] (x : ℝ)
    (E : (α → Bool) → Prop) (F : (β → Bool) → Prop) :
    bernoulliProb x (fun w : α ⊕ β → Bool => E (w ∘ Sum.inl) ∧ F (w ∘ Sum.inr)) =
      bernoulliProb x E * bernoulliProb x F := by
  have h (a : α → Bool) (b : β → Bool) :
      eventValue (E a ∧ F b) = eventValue (E a)*eventValue (F b) := by
    by_cases he : E a <;> by_cases hf : F b <;> simp [eventValue, he, hf]
  unfold bernoulliProb
  rw [bernoulliAvg_sum]
  change bernoulliAvg x (fun a => bernoulliAvg x (fun b => eventValue (E a ∧ F b))) = _
  simp_rw [h, bernoulliAvg_const_mul, bernoulliAvg_mul_const]

/-- Tests living on disjoint coordinate blocks are independent. -/
theorem bernoulliProb_all_blocks {ι : Type*} {τ : ι → Type*} [Fintype ι] [∀ i, Fintype (τ i)]
    (x : ℝ) (E : ∀ i, (τ i → Bool) → Prop) :
    bernoulliProb x (fun w : (Σ i, τ i) → Bool => ∀ i, E i (fun z => w ⟨i,z⟩)) =
      ∏ i, bernoulliProb x (E i) := by
  classical
  let _ : DecidableEq (Σ i, τ i) := Classical.decEq _
  let e := Equiv.piCurry (α := ι) (β := τ) (fun _ _ => Bool)
  unfold bernoulliProb bernoulliAvg
  calc
    _ = ∑ w : ∀ i, τ i → Bool, ∏ i, bernoulliWeight x (w i)*eventValue (E i (w i)) := by
      refine Fintype.sum_equiv e
        (fun w => bernoulliWeight x w * eventValue (∀ i, E i (fun z => w ⟨i,z⟩)))
        (fun w => ∏ i, bernoulliWeight x (w i)*eventValue (E i (w i))) (fun w => ?_)
      rw [prod_mul_distrib]
      change bernoulliWeight x w * eventValue (∀ i, E i (fun z => w ⟨i,z⟩)) =
        (∏ i, bernoulliWeight x (fun z => w ⟨i,z⟩)) *
          ∏ i, eventValue (E i (fun z => w ⟨i,z⟩))
      simp only [bernoulliWeight, Fintype.prod_sigma]
      congr 1
      by_cases h : ∀ i, E i (fun z => w ⟨i,z⟩)
      · simp [eventValue, h]
      · obtain ⟨i, hi⟩ := not_forall.mp h
        rw [prod_eq_zero (mem_univ i) (by simp [eventValue, hi])]
        simp [eventValue, h]
    _ = _ := by
      simpa only [Fintype.piFinset_univ] using
        (prod_univ_sum (fun i => (univ : Finset (τ i → Bool)))
          (fun i w => bernoulliWeight x w*eventValue (E i w))).symm

section Profile

variable {L N : Type*} {τ : N → Type*} [Fintype L] [Fintype N] [∀ i, Fintype (τ i)]

/-- The split event consists of the leaf tests, the non-leaf tests, and the own test. -/
def splitWin (first : ∀ i, τ i) (w : L ⊕ (Σ i, τ i) → Bool) : Prop :=
  (∃ l : L, w (Sum.inl l) = true) ∨ (∃ i : N, ∀ a : τ i, w (Sum.inr ⟨i,a⟩) = true) ∨
    (∀ l : L, w (Sum.inl l) = true) ∧ (∀ i : N, w (Sum.inr ⟨i,first i⟩) = true)

theorem bernoulliProb_splitWin (x : ℝ) (first : ∀ i, τ i) :
    bernoulliProb x (splitWin (L := L) first) =
      1 - (1-x)^(Fintype.card L) * (∏ i, (1-x^(Fintype.card (τ i)))) +
      (if Fintype.card L = 0 then x^(Fintype.card N) *
        (∏ i, (1-x^(Fintype.card (τ i)-1))) else 0) := by
  classical
  let E (w : L ⊕ (Σ i, τ i) → Bool) :=
    (∀ l : L, w (Sum.inl l) = false) ∧
      (∀ i : N, ¬∀ a : τ i, w (Sum.inr ⟨i,a⟩) = true)
  let F (w : L ⊕ (Σ i, τ i) → Bool) :=
    (∀ l : L, w (Sum.inl l) = true) ∧ (∀ i : N, w (Sum.inr ⟨i,first i⟩) = true)
  have hE : bernoulliProb x E =
      (1-x)^(Fintype.card L) * (∏ i, (1-x^(Fintype.card (τ i)))) := by
    change bernoulliProb x (fun w => (fun a : L → Bool => ∀ l, a l = false) (w ∘ Sum.inl) ∧
      (fun b : (Σ i, τ i) → Bool => ∀ i, ¬∀ a : τ i, b ⟨i,a⟩ = true) (w ∘ Sum.inr)) = _
    rw [bernoulliProb_and_sum x (fun a : L → Bool => ∀ l, a l = false)
      (fun b : (Σ i, τ i) → Bool => ∀ i, ¬∀ a : τ i, b ⟨i,a⟩ = true),
      bernoulliProb_all_eq, bernoulliProb_all_blocks x (fun i (w : τ i → Bool) => ¬∀ a, w a = true)]
    simp only [bernoulliProb_not, bernoulliProb_all_eq, Bool.false_eq_true, ite_false, ite_true]
  have hEF : bernoulliProb x (fun w => E w ∧ F w) =
      if Fintype.card L = 0 then x^(Fintype.card N) *
        (∏ i, (1-x^(Fintype.card (τ i)-1))) else 0 := by
    by_cases hL : Fintype.card L = 0
    · let _ : IsEmpty L := Fintype.card_eq_zero_iff.mp hL
      have he (w : L ⊕ (Σ i, τ i) → Bool) : E w ∧ F w ↔
          (fun _ : L → Bool => True) (w ∘ Sum.inl) ∧
            (fun b : (Σ i, τ i) → Bool =>
              ∀ i, b ⟨i,first i⟩ = true ∧ ¬∀ a : τ i, b ⟨i,a⟩ = true) (w ∘ Sum.inr) := by
        constructor
        · rintro ⟨⟨_, he⟩, _, hf⟩
          exact ⟨trivial, fun i => ⟨hf i, he i⟩⟩
        · rintro ⟨_, h⟩
          exact ⟨⟨fun l => isEmptyElim l, fun i => (h i).2⟩,
            ⟨fun l => isEmptyElim l, fun i => (h i).1⟩⟩
      rw [bernoulliProb_congr x he,
        bernoulliProb_and_sum x (fun _ : L → Bool => True)
          (fun b : (Σ i, τ i) → Bool => ∀ i, b ⟨i,first i⟩ = true ∧ ¬∀ a : τ i, b ⟨i,a⟩ = true),
        bernoulliProb_all_blocks x (fun i (w : τ i → Bool) => w (first i) = true ∧ ¬∀ a, w a = true),
        ite_eq_left hL]
      have hprobTrue : bernoulliProb x (fun _ : L → Bool => True) = 1 := by
        simp [bernoulliProb, eventValue, bernoulliAvg_const]
      have hpow : x^(Fintype.card N) = ∏ _ : N, x := by simp
      rw [hprobTrue, one_mul, hpow, ← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      rw [bernoulliProb_and_not_of_imp x _ _ (fun w h => h (first i)),
        bernoulliProb_coord, bernoulliProb_all_eq, ite_eq_left (show true = true by rfl)]
      have hcard : 0 < Fintype.card (τ i) := Fintype.card_pos_iff.mpr ⟨first i⟩
      have hp : x^(Fintype.card (τ i)) = x*x^(Fintype.card (τ i)-1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [hp]
      ring
    · obtain ⟨l⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hL)
      rw [ite_eq_right hL]
      have he (w : L ⊕ (Σ i, τ i) → Bool) : (E w ∧ F w) ↔ False := by
        refine ⟨fun h => ?_, False.elim⟩
        have hf := h.2.1 l
        rw [h.1.1 l] at hf
        exact Bool.noConfusion hf
      rw [bernoulliProb_congr x he]
      simp [bernoulliProb, eventValue, bernoulliAvg_const]
  have hsplit (w : L ⊕ (Σ i, τ i) → Bool) :
      eventValue (splitWin first w) + eventValue (E w) =
        1+eventValue (E w ∧ F w) := by
    have he : ¬ E w ↔
        (∃ l : L, w (Sum.inl l) = true) ∨ (∃ i : N, ∀ a : τ i, w (Sum.inr ⟨i,a⟩) = true) := by
      simp only [E, not_and_or, not_forall, not_exists, not_not, Bool.not_eq_false]
    have hwin : splitWin first w ↔ ¬ E w ∨ F w := by
      rw [he]
      exact or_assoc.symm
    by_cases hEw : E w <;> by_cases hFw : F w <;>
      simp [eventValue, hwin, hEw, hFw]
  have h := bernoulliAvg_add x (fun w => eventValue (splitWin first w)) (fun w => eventValue (E w))
  rw [show (fun w => eventValue (splitWin first w) + eventValue (E w)) =
    (fun w => 1+eventValue (E w ∧ F w)) from funext hsplit,
    bernoulliAvg_add, bernoulliAvg_const] at h
  change 1+bernoulliProb x (fun w => E w ∧ F w) = bernoulliProb x (splitWin first)+bernoulliProb x E at h
  rw [hE, hEF] at h
  linarith only [h]

end Profile

end KiwiLean.AuditC3

#print axioms KiwiLean.AuditC3.bernoulliProb_splitWin
