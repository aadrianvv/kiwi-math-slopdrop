import KiwiLean.R412.SearchTerminalCarrierPhysicalJoin
import KiwiLean.R412.SearchUnchargedSubmission

/-! Literal original after-grid branch. This removes the old functional
submission wrapper without weakening its semantics, including the
hard reject and retry distinctions. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option linter.unusedSectionVars false
namespace KiwiLean.R412.BitWork
open Routing Perturbation.Exact Bump.Exact Stretch.Cone.Run Scheme.Catalogue.Junctions PrivateGrid
open scoped Classical
variable {X I E A F L Q Y Z V : Type}
  [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [Fintype Q]
  [Fintype F] [DecidableEq F] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype V] [DecidableEq V]
variable {M N m l k : ℕ} {n : E→ℕ}

theorem finalAnswer_literal (J : Blueprint X E A F Z) (W : Menu X I E Q) (B : Tables X I L E N m n)
    (aux : Finset X) (D : Diagram Y F) (u : Y→X⊕Z) (g : Adj V) (mt : V→X⊕Z)
    (s : Accepted X E M m l k) :
    let Q:=W.bins B aux s.report l
    J.finalAnswer W B aux D u g mt (some s.report) (some s.colors) s.grid =
      (if decide (W.extras=aux.card)&&Q.permit l M k then
        if Q.crowded s.colors s.grid then none else
          some (Carrier.finish J s B.vertices (10*B.b^2*s.report.S.amp*(ampScale W.Δ M)) D u g mt (Fintype.card X))
       else some none) := by
  dsimp only
  unfold Blueprint.finalAnswer Menu.tryFinal Menu.tryGrid
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  split
  · split
    · rfl
    · rfl
  · rfl

#print axioms finalAnswer_literal
end KiwiLean.R412.BitWork
