import KiwiLean.R412.SearchPinFacts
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

theorem anchor_exact (hr : ∀ e,(w.scheme o).ruler e=Ruler.fromIndex (hn e) ((P.plot g xs o a).scheme.ruler e))
    (j : w.Pins) : (w.scheme o).anchor j=(P.plot g xs o a).scheme.anchor (P.pinNames w o a hn j) := by
  rcases j with ⟨e,k⟩
  let U := (w.scheme o).ruler e
  let V := (P.plot g xs o a).scheme.ruler e
  let k₁ := k.cast (congrArg (·+1) (hn e))
  let u : w.Pins := ⟨e,k⟩
  let v : (P.plot g xs o a).Pins := ⟨e,k₁⟩
  have t₁ : (w.scheme o).anchor u=U.site k := raw_anchor w o u
  have t₂ : U.site k=V.site k₁ := cast_site U V (hn e) (hr e) k
  have t₃ : (P.plot g xs o a).scheme.anchor v=V.site k₁ := plotted_anchor (P.plot g xs o a) e k₁
  have t₄ : P.pinNames w o a hn u=v := P.pin_apply w o a hn e k
  exact (t₁.trans (t₂.trans t₃.symm)).trans (congrArg (P.plot g xs o a).scheme.anchor t₄.symm)

#print axioms anchor_exact
end KiwiLean.R412.Routing.Diagram.Search.Physical
