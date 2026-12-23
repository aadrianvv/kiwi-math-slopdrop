import KiwiLean.R412.SearchPhysicalRails
import KiwiLean.R412.SearchLegTransport

/-! The row accepted by the common uniform preprocessing, not just some
geometry depending on an optimum, is the actual forest/atlas input up to
its explicitly recoverable pin, palette, and directed-end names. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 55000
open Finset
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Physical
open Adaptive Stretch.Cone.Run Spread
variable {X V₀ E₀ : Type} {H₀ : Diagram V₀ E₀} {G : SimpleGraph X} {D h : ℕ}
  (P : Physical H₀ G D h) [Fintype X] [DecidableEq X] {g : Adj X} {xs : List X}

variable (w : P.shape.PreparedRow g xs P.clues D) (o : X) (a : P.run.oriented.Rails)
  (htag : ∀ z,w.tag z=P.targetTag z)
  (hn : ∀ e,P.shape.rowSteps g P.clues D w.tag e=a.steps e)

private def buildPinEquiv {E : Type} (r s : E → ℕ) (hk : ∀ e,r e=s e) :
    (Σ e,Fin (r e+1)) ≃ (Σ e,Fin (s e+1)) :=
  Equiv.sigmaCongrRight (fun e => finCongr (congrArg (·+1) (hk e)))

def pinNames : w.Pins ≃ (P.plot g xs o a).Pins :=
  buildPinEquiv (P.shape.rowSteps g P.clues D w.tag) a.steps hn

#print axioms pinNames
end KiwiLean.R412.Routing.Diagram.Search.Physical
