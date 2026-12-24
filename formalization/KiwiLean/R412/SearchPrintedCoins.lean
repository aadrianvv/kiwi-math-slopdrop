import KiwiLean.R412.SearchRawDeck
import KiwiLean.R412.SearchAllRowBudget
import KiwiLean.R412.SearchTapeReserve

/-! A single exponent, fixed with H, controls the bits in every actual
decoded trial tape, including tapes for wrong guesses. No LP success or
bounded-resource oracle is required to state this estimate. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 650000
open Finset
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Stretch.Cone.Run Perturbation.Exact Spread
variable {X V E : Type} {H : Diagram V E} [Fintype X] [DecidableEq X] {h D : ℕ} {b : Shape h}
  {g : Adj X} {xs : List X} {c : b.Clues X} (w : b.PreparedRow g xs c D) (o : X) (all : ∀ x,x ∈ xs)

def coinShape : Schema.CoinShape h where
  n := Fintype.card X
  z := count (b := b) (X := X)
  e := Fintype.card b.Cells
  m := w.numCols
  vertices := by
    change Fintype.card (X ⊕ b.Nodes) ≤ Fintype.card X+4*h
    rw [Fintype.card_sum]; exact Nat.add_le_add_left b.sizes.1 _
  edges := b.cell_count
  columns := by
    let _ : Nonempty (TreeId (b := b) (X := X)) := ⟨⟨0,Nat.pow_pos (nonzero (b := b) o)⟩⟩
    let A := w.scheme o
    have hc : w.numCols=A.sheet.size :=
      (Fintype.card_congr (Equiv.refl w.Column : w.Column ≃ A.sheet.Columns)).trans A.sheet.columns_card
    exact hc.le.trans (w.all_matrices o).1

theorem words_actual [Nonempty b.Cells] (p : Placement H b) (scr : b.Script) :
    (w.toCode p scr o all).words=(w.coinShape o).coins := rfl
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow

namespace KiwiLean.R412.Routing.Diagram.Search
open Shape.PreparedRow
theorem bits_in_one_trial (h : ℕ) : ∃ k : ℕ, ∀ {V E X : Type} (H : Diagram V E)
    [Fintype X] [DecidableEq X] {b : Shape h} [Nonempty b.Cells] {g : Stretch.Cone.Run.Adj X}
    {xs : List X} {c : b.Clues X} {D : ℕ} (w : b.PreparedRow g xs c D) (p : Placement H b)
    (scr : b.Script) (o : X) (hx : ∀ x,x ∈ xs), (w.toCode p scr o hx).words ≤ (Fintype.card X+2)^k := by
  obtain ⟨k,hk⟩ := Schema.CoinShape.source_polynomial h
  refine ⟨k,?_⟩
  intro V E X H fi de b hb g xs c D w p scr o hx
  exact (w.words_actual o hx p scr).le.trans (hk _)

#print axioms bits_in_one_trial
end KiwiLean.R412.Routing.Diagram.Search
