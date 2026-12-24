import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# R191, §§4–5: overlap and face counts

These are deterministic cardinality estimates, not probability estimates.
Faces are represented by their vertex sets. The incidence hypotheses in the
last theorem are explicit: the polyhedral argument giving them is separate.
-/
namespace KiwiLean.R191
open Finset

/-- Ordered pairs of defining d-subsets, with precisely l shared indices. -/
def overlapPairs (n d l : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (((univ : Finset (Fin n)).powersetCard d) ×ˢ ((univ : Finset (Fin n)).powersetCard d)).filter
    fun p => (p.1 ∩ p.2).card = l

@[simp] theorem mem_overlapPairs {n d l : ℕ} {p : Finset (Fin n) × Finset (Fin n)} :
    p ∈ overlapPairs n d l ↔ p.1.card = d ∧ p.2.card = d ∧ (p.1 ∩ p.2).card = l := by
  simp [overlapPairs, mem_powersetCard, and_assoc]

/-- Every pair with the right sizes appears exactly once in the overlap partition. -/
theorem sum_overlapPairs {M : Type*} [AddCommMonoid M] (n d : ℕ)
    (f : Finset (Fin n) × Finset (Fin n) → M) :
    ∑ l ∈ range (d+1), ∑ p ∈ overlapPairs n d l, f p =
      ∑ p ∈ ((univ : Finset (Fin n)).powersetCard d ×ˢ
        (univ : Finset (Fin n)).powersetCard d), f p := by
  simp only [overlapPairs, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  have h : (p.1 ∩ p.2).card ≤ d :=
    (card_le_card inter_subset_left).trans (mem_powersetCard.mp (mem_product.mp hp).1).2.le
  rw [sum_eq_single_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le h)) (fun l _ hl => ite_eq_right (Ne.symm hl))]
  exact ite_eq_left rfl

/-- Choose the first d-set, record the overlapping subset of it, and choose
the other d-l indices. Ignoring disjointness in the last choice only overcounts. -/
theorem card_overlapPairs_le (n d l : ℕ) :
    (overlapPairs n d l).card ≤ 2 ^ d * n ^ (2*d - l) := by
  by_cases hl : l ≤ d
  · let U := (univ : Finset (Fin n))
    let extensions (A : Finset (Fin n)) :=
      (A.powerset ×ˢ U.powersetCard (d-l)).image (fun p => (A, p.2 ∪ p.1))
    have cover : overlapPairs n d l ⊆ (U.powersetCard d).biUnion extensions := by
      rintro ⟨A, B⟩ hp
      obtain ⟨ha, hb, hi⟩ := mem_overlapPairs.mp hp
      refine mem_biUnion.mpr ⟨A, mem_powersetCard.mpr ⟨subset_univ A, ha⟩, ?_⟩
      refine mem_image.mpr ⟨(B ∩ A, B \ A), mem_product.mpr ⟨mem_powerset.mpr
        inter_subset_right, mem_powersetCard.mpr ⟨subset_univ _, ?_⟩⟩, ?_⟩
      · change B.card = d at hb
        change (A ∩ B).card = l at hi
        rw [card_sdiff, hb, hi]
      · simp only [sdiff_union_inter]
    have hsize : ∀ A ∈ U.powersetCard d, (extensions A).card ≤ 2 ^ d * n ^ (d-l) := by
      intro A ha
      apply card_image_le.trans
      rw [card_product, card_powerset, (mem_powersetCard.mp ha).2, card_powersetCard]
      simp only [U, card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (Nat.choose_le_pow n (d-l))
    apply (card_le_card cover).trans
    apply (card_biUnion_le_card_mul _ _ _ hsize).trans
    rw [card_powersetCard, show U.card = n by simp [U], show 2*d-l = d+(d-l) by omega,
      pow_add, mul_left_comm (2^d)]
    exact Nat.mul_le_mul (Nat.choose_le_pow n d) le_rfl
  · have e : overlapPairs n d l = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨ha, _, hi⟩ := mem_overlapPairs.mp hp
      exact hl (hi ▸ ha ▸ (card_le_card (inter_subset_left : p.1 ∩ p.2 ⊆ p.1)))
    simp [e]

variable {α : Type*} [DecidableEq α]

/-- One common envelope for gains and losses: every face counted at a visible
facet F is a subset of F with the possible addition of the new vertex x.
There is no need to charge each possible ridge separately. -/
theorem face_count_change_le {old new visible : Finset (Finset α)} {x : α} {d : ℕ}
    (hsize : ∀ F ∈ visible, F.card ≤ d)
    (hloss : ∀ A ∈ old, A ∉ new → ∃ F ∈ visible, A ⊆ F)
    (hgain : ∀ A ∈ new, A ∉ old → ∃ F ∈ visible, A ⊆ insert x F) :
    |(new.card : ℝ) - old.card| ≤ 2 ^ (d+1) * visible.card := by
  let cover := visible.biUnion fun F => (insert x F).powerset
  have hc : cover.card ≤ 2 ^ (d+1) * visible.card := by
    rw [mul_comm]
    apply card_biUnion_le_card_mul
    intro F hF
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide)
      ((card_insert_le x F).trans (Nat.add_le_add_right (hsize F hF) 1))
  have hl : old \ new ⊆ cover := by
    intro A hA
    obtain ⟨ha, hb⟩ := mem_sdiff.mp hA
    obtain ⟨F, hF, hs⟩ := hloss A ha hb
    exact mem_biUnion.mpr ⟨F, hF, mem_powerset.mpr (hs.trans (subset_insert _ _))⟩
  have hg : new \ old ⊆ cover := by
    intro A hA
    obtain ⟨ha, hb⟩ := mem_sdiff.mp hA
    obtain ⟨F, hF, hs⟩ := hgain A ha hb
    exact mem_biUnion.mpr ⟨F, hF, mem_powerset.mpr hs⟩
  have h₁ : old.card ≤ 2 ^ (d+1) * visible.card + new.card :=
    card_le_card_sdiff_add_card.trans
      (Nat.add_le_add_right ((card_le_card hl).trans hc) _)
  have h₂ : new.card ≤ 2 ^ (d+1) * visible.card + old.card :=
    card_le_card_sdiff_add_card.trans
      (Nat.add_le_add_right ((card_le_card hg).trans hc) _)
  have p := Nat.cast_le (α := ℝ) |>.mpr h₁
  have q := Nat.cast_le (α := ℝ) |>.mpr h₂
  push_cast at p q
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end KiwiLean.R191
