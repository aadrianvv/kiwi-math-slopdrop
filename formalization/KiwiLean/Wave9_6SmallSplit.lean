module

public import KiwiLean.Wave9_6MatchingPatterns
import Mathlib.Tactic.FinCases

/-! Deleting one label class of a split leaves the three-main-label pattern. -/
public section
namespace KiwiLean.Wave9_6

open Finset

private theorem split_toggle {Λ : Type*} (a a' b b' c c' : Λ) {i j : Fin 4}
    (hji : j ≠ i) :
    let f := splitRepresentative a a' b b' c c' j
    let m := splitRepresentative a' a b' b c' c i
    (f 0 = m 0 ∧ f 1 = m 1) ∨ (f 0 = m 0 ∧ f 2 = m 2) ∨ (f 1 = m 1 ∧ f 2 = m 2) := by
  fin_cases i <;> fin_cases j <;> simp [splitRepresentative] at hji ⊢

/-- The canonical split gives a three-main-label pattern after removing any
one part. The three labels are obtained by toggling that part's coordinates. -/
theorem split_label_parts_with_reduction {V : Type*} [DecidableEq V]
    (G : ColourGraph V) (S : Finset V) (σ : Equiv.Perm (Fin 3))
    (hS : SplitLabelPattern (fun x => componentLabel G x ∘ σ) S) :
    ∃ P : SplitParts G S σ, ∀ i : Fin 4,
      ThreeLabelPattern (fun x => componentLabel G x ∘ σ) (S \ P.part i) := by
  obtain ⟨P,a,a',b,b',c,c',types⟩ := split_label_parts_with_types G S σ hS
  refine ⟨P,fun i => ?_⟩
  let main := splitRepresentative a' a b' b c' c i
  refine ⟨main 0,main 1,main 2,?_⟩
  intro x hx
  obtain ⟨hxS,hxi⟩ := mem_sdiff.mp hx
  obtain ⟨j,hxj⟩ := P.cover x hxS
  have hji : j ≠ i := fun he => hxi (he ▸ hxj)
  have ht := split_toggle a a' b b' c c' hji
  simpa only [main, types j x hxj] using ht

/-- A small part can be discarded with a loss of at most its prescribed
upper bound. Otherwise all four canonical parts exceed that bound. -/
theorem split_pattern_or_three_after_loss {V : Type*} [DecidableEq V]
    (G : ColourGraph V) (S : Finset V) (σ : Equiv.Perm (Fin 3)) (b : ℕ)
    (hS : SplitLabelPattern (fun x => componentLabel G x ∘ σ) S) :
    (∃ P : SplitParts G S σ, ∀ i : Fin 4, b < (P.part i).card) ∨
    ∃ R : Finset V, R ⊆ S ∧ S.card ≤ R.card+b ∧
      ThreeLabelPattern (fun x => componentLabel G x ∘ σ) R := by
  obtain ⟨P,reduce⟩ := split_label_parts_with_reduction G S σ hS
  by_cases h : ∀ i, b < (P.part i).card
  · exact Or.inl ⟨P,h⟩
  · push Not at h
    obtain ⟨i,hi⟩ := h
    exact Or.inr ⟨S \ P.part i,sdiff_subset,
      (card_le_card_sdiff_add_card (s := S) (t := P.part i)).trans (Nat.add_le_add_left hi _),
      reduce i⟩

#print axioms split_pattern_or_three_after_loss

end KiwiLean.Wave9_6
