module

public import KiwiLean.P16a.SupportPairs
public import KiwiLean.P16a.CrossSplit
public import KiwiLean.P16a.Forest

/-! A common interface for the two crossover thinning cases. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset Bicycle Real
open scoped Nat.Prime

/-- The thinning hypothesis on labels with a given condition on their prime supports. -/
def CrossThin (t X M : ℕ) (D : ℝ) (Q : Finset ℕ → Prop) : Prop :=
  ∀ {ι : Type} [DecidableEq ι] (E : Finset ι) (P : ι → Finset ℕ),
    (t:ℝ)/1000 ≤ E.card → E.card ≤ t → (∀ i ∈ E, P i ⊆ Nat.primesLE X) →
    (∀ i ∈ E, Q (P i)) →
      ∃ T ⊆ E, (T.biUnion P).card + M ≤ T.card ∧ (T.card:ℝ) ≤ 10^9*M*D

variable {n t X M : ℕ} {D : ℝ} {Q : Finset ℕ → Prop}

/-- Truncate an oversized input family before thinning. -/
lemma CrossThin.apply (h : CrossThin t X M D Q) {ι : Type} [DecidableEq ι]
    (E : Finset ι) (P : ι → Finset ℕ) (he : t ≤ 1000*E.card)
    (hp : ∀ i ∈ E, P i ⊆ Nat.primesLE X) (hq : ∀ i ∈ E, Q (P i)) :
    ∃ T ⊆ E, (T.biUnion P).card + M ≤ T.card ∧ (T.card:ℝ) ≤ 10^9*M*D := by
  obtain ⟨B,hb,hc⟩ := exists_subset_card_eq (min_le_left E.card t)
  have he' : (t:ℝ)/1000 ≤ B.card := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show t ≤ B.card*1000 by omega)
  obtain ⟨T,ht,hg,hs⟩ := h B P he' (by omega)
    (fun i hi => hp i (hb hi)) (fun i hi => hq i (hb hi))
  exact ⟨T,ht.trans hb,hg,hs⟩

namespace CrossLift

variable {A : Finset ℕ} {a b : ℕ → ℕ}

/-- Only the terminal labels contribute small primes not already paid
for by the reservoir below n divided by the square of the cutoff. -/
def terminalSupport (X : ℕ) (a b : ℕ → ℕ) (B : Finset ℕ) : Finset ℕ :=
  (B.filter fun i => a i = b i).biUnion fun i => i.primeFactors ∩ Nat.primesLE X

lemma support_bound (H : MiddleGraph A n X a b) {B : Finset ℕ} (hB : B ⊆ A) :
    (B.biUnion Nat.primeFactors).card ≤ (vertices a b B).card + π (n/X^2) +
      (terminalSupport X a b B).card := by
  have hs : B.biUnion Nat.primeFactors ⊆
      vertices a b B ∪ Nat.primesLE (n/X^2) ∪ terminalSupport X a b B := by
    intro p hp
    by_cases h : p ∈ Nat.primesLE X
    · obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
      by_cases he : a i = b i
      · exact mem_union_right _ (mem_biUnion.mpr
          ⟨i,mem_filter.mpr ⟨hi,he⟩,mem_inter.mpr ⟨hp,h⟩⟩)
      exact mem_union_left _ (mem_union_right _
        (H.ordinary i (hB hi) he (mem_inter.mpr ⟨hp,h⟩)))
    · rw [H.vertices_eq hB]
      exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩))
  rw [← Nat.primesLE_card_eq_primeCounting]
  exact ((card_le_card hs).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right (card_union_le _ _) _)

end CrossLift
end KiwiLean.P16a
