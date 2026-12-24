import KiwiLean.R399.Traces
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/-!
# R399 §4: finding a small probe on the current disagreement set

A deterministic averaging argument replaces sampling with replacement.
Repeatedly keep at most half the unhit pairs. All counts concern traces
on the current Z; the final column set and the post hoc partition are
not used here.
-/

set_option autoImplicit false
open Finset
open scoped Classical

namespace KiwiLean.R399

variable {C T R : Type*}

private theorem half_split (hit : T → C → Prop) (Z : Finset C) (P : Finset T)
    (hz : Z.Nonempty) (hp : ∀ p ∈ P, Z.card ≤ 2*(Z.filter (hit p)).card) :
    ∃ x ∈ Z, 2 * (P.filter fun p => ¬hit p x).card ≤ P.card := by
  by_contra! h
  have he : ∑ x ∈ Z, (P.filter fun p => ¬hit p x).card =
      ∑ p ∈ P, (Z.filter fun x => ¬hit p x).card := by
    simp only [card_filter]
    rw [sum_comm]
  have h₁ : Z.card * P.card < ∑ x ∈ Z, 2 * (P.filter fun p => ¬hit p x).card := by
    have hh := sum_lt_sum_of_nonempty hz h
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using hh
  have h₂ : (∑ p ∈ P, 2 * (Z.filter fun x => ¬hit p x).card) ≤ P.card * Z.card := by
    refine sum_le_card_nsmul _ _ _ (fun p h' => ?_)
    have := card_filter_add_card_filter_not (s := Z) (hit p)
    have := hp p h'
    omega
  rw [← mul_sum,he,mul_sum,Nat.mul_comm Z.card] at h₁
  exact h₁.not_ge h₂

/-- Fewer than 2^w sets, each covering at least half the columns, admit
a hitting set of size at most w. -/
theorem hit_heavy (hit : T → C → Prop) (Z : Finset C) (P : Finset T)
    (hz : Z.Nonempty) (hp : ∀ p ∈ P, Z.card ≤ 2*(Z.filter (hit p)).card)
    {w : ℕ} (hw : P.card < 2^w) :
    ∃ W ⊆ Z, W.card ≤ w ∧ ∀ p ∈ P, ∃ x ∈ W, hit p x := by
  induction w generalizing P with
  | zero =>
    have h : P = ∅ := card_eq_zero.mp (by simp only [pow_zero] at hw; omega)
    exact ⟨∅,empty_subset _,le_rfl,by simp [h]⟩
  | succ w ih =>
    obtain ⟨x,hx,hs⟩ := half_split hit Z P hz hp
    rw [pow_succ] at hw
    obtain ⟨W,hW,hc,hh⟩ := ih (P.filter fun p => ¬hit p x)
      (fun p hp' => hp p (mem_filter.mp hp').1) (by omega)
    refine ⟨insert x W,insert_subset hx hW,(card_insert_le _ _).trans (Nat.succ_le_succ hc),?_⟩
    intro p hp'
    by_cases h : hit p x
    · exact ⟨x,mem_insert_self _ _,h⟩
    obtain ⟨y,hy,he⟩ := hh p (mem_filter.mpr ⟨hp',h⟩)
    exact ⟨y,mem_insert_of_mem hy,he⟩

private def pairHit (p : Finset C × Finset C) (x : C) := (x ∈ p.1) ≠ (x ∈ p.2)

/-- The probe is chosen using only Z, on the full row family. With
Z of size 8k² set h=4k². -/
theorem exists_probe [Fintype R] {row : R → C → Prop} {a w h : ℕ}
    (ht : TraceBound row a) {Z : Finset C} (hz : Z.Nonempty)
    (hh : Z.card ≤ 2*h) (hw : (a*Z.card)^2 < 2^w) :
    ∃ W : Finset C, Probe row h Z W ∧ W.card ≤ w := by
  let T := univ.image (trace row Z)
  let P := (T ×ˢ T).filter fun p => h ≤ (Z.filter (pairHit p)).card
  have hp : ∀ p ∈ P, Z.card ≤ 2*(Z.filter (pairHit p)).card :=
    fun p h' => hh.trans (Nat.mul_le_mul_left _ (mem_filter.mp h').2)
  have hc : P.card < 2^w := by
    refine lt_of_le_of_lt (card_filter_le _ _) (lt_of_le_of_lt ?_ hw)
    rw [card_product,← sq]
    exact Nat.pow_le_pow_left (ht Z hz) _
  obtain ⟨W,hW,hc',hprobe⟩ := hit_heavy pairHit Z P hz hp hc
  refine ⟨W,⟨hW,?_⟩,hc'⟩
  intro u v huv hagree
  let p := (trace row Z u,trace row Z v)
  have he (x : C) (hx : x ∈ Z) : pairHit p x ↔ row u x ≠ row v x := by
    simp [pairHit,p,mem_trace,hx]
  have hm : p ∈ P := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ (mem_univ u),
      mem_image_of_mem _ (mem_univ v)⟩,?_⟩
    have hEq : Z.filter (pairHit p) = disagree row Z u v := filter_congr he
    rwa [hEq]
  obtain ⟨x,hx,hh'⟩ := hprobe p hm
  exact (he x (hW hx)).mp hh' (hagree x hx)

end KiwiLean.R399
