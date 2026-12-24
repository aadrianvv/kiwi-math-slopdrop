import KiwiLean.P6b.CrossSlots
import KiwiLean.P6b.ThresholdBox

/-! A partition given by a coloring supplies exactly the permutation
slots used by the multipartite estimate. Empty classes are allowed. -/
namespace KiwiLean.P6b
open Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V]

private def colorIndex (c : V → I) (i : I) :
    Fin (colorPart c i).card ≃ {v // c v = i} :=
  (Fintype.equivFinOfCardEq (α := {v // c v = i})
    (Fintype.card_subtype (fun v ↦ c v = i))).symm

def colorSlots (c : V → I) : (Σ i, Fin (colorPart c i).card) ≃ V :=
  (Equiv.sigmaCongrRight (colorIndex c)).trans (Equiv.sigmaFiberEquiv c)

theorem colorSlots_color (c : V → I) (i : I) (j : Fin (colorPart c i).card) :
    c (colorSlots c ⟨i,j⟩) = i := (colorIndex c i j).property

theorem colorSlots_missing (G : SimpleGraph V) (c : V → I) (Δ : ℕ)
    (hdeg : ∀ x, (crossMiss G c x).card ≤ Δ) :
    Tail.Missing G (fun i j ↦ colorSlots c ⟨i,j⟩) Δ := by
  apply missing_of_crossMiss G c (fun i j ↦ colorSlots c ⟨i,j⟩) Δ _
    (colorSlots_color c) (fun _ _ ↦ hdeg _)
  intro i x y h
  exact eq_of_heq (Sigma.mk.inj ((colorSlots c).injective h)).2

#print axioms colorSlots_missing
end
end KiwiLean.P6b
