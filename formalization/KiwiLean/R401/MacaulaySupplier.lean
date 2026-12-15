import KiwiLean.ThirdParty.AnthropicMacaulay.Growth
import KiwiLean.R401.MacaulayTransport

/-!
# R401: ordinary Macaulay growth

The separate Apache-2.0 supplier proves the numbered homogeneous-quotient
inequality. The checked Kiwi transport identifies its finite search with
colex raising and handles renaming and the empty variable alphabet.
-/

set_option autoImplicit false

namespace KiwiLean.R401.MacaulaySupplier

open FreeVariableHilbert InverseSystemQuotient MacaulayTransport
open KiwiLean.ThirdParty

theorem supplier_piece_eq {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) (l : ℕ) :
    AnthropicMacaulay.piece I l = quotientPiece I l := rfl

theorem supplier_recurrence : GreatestTopRecurrence AnthropicMacaulay.macaulayPow :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

/-- Ordinary Macaulay for all fields, on the actual homogeneous quotient. -/
theorem ordinary_macaulay_hilbert_growth (K : Type*) [Field K] : MacaulayHilbertGrowth K := by
  apply hilbert_growth_of_numbered supplier_recurrence
  intro n l positive I hom
  exact AnthropicMacaulay.finrank_piece_succ_le_macaulayPow n l positive K I hom

end KiwiLean.R401.MacaulaySupplier
