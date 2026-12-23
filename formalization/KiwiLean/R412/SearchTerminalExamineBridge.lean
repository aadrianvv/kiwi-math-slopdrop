import KiwiLean.R412.SearchTerminalExamine
import KiwiLean.R412.SearchTerminalFrame
import KiwiLean.R412.SearchTerminalFrameTransport

/-! The emitted frame is the original source-labelled Frame.render.
Its ordinal copy is used only for the finite shortest-path verifier;
the same native rational score is recovered on the original labels. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing Stretch.Cone.Run
variable {n z t e f y v : ℕ}

def ordinalPaths (a : (Fin n⊕Fin z)≃Fin t) (path : Fin f→List (Fin n⊕Fin z)×ℕ) (g : Fin f) :
    List (Fin t)×ℕ :=
  let p:=path g
  (p.1.map a,p.2+(p.1.length+1)*(n+z+t+1))
def ordinalFees (a : (Fin n⊕Fin z)≃Fin t) (fee : Fin f→(Fin n⊕Fin z)→(Fin n⊕Fin z)→ℕ×ℕ)
    (g : Fin f) (x y : Fin t) : ℕ×ℕ :=
  let p:=fee g (a.symm x) (a.symm y)
  (p.1,p.2+2*(n+z+t+1))

theorem ordinalFrame_read (a : (Fin n⊕Fin z)≃Fin t) (path : Fin f→List (Fin n⊕Fin z)×ℕ)
    (fee : Fin f→(Fin n⊕Fin z)→(Fin n⊕Fin z)→ℕ×ℕ) :
    frameFromReads (ordinalPaths a path) (ordinalFees a fee)=
      (Frame.mk (fun g=>(path g).1) (fun g x y=>(fee g x y).1)).rename a := rfl

theorem renderedFrame_read (xs : List (Fin e)) (piece : Fin e→Fin f) (src dst : Fin f→Fin n⊕Fin z)
    (internal : Fin e→Bool) (order : Fin e→List (Fin n)×ℕ) (d : Fin n→Fin n→ℕ×ℕ) (N : ℕ) :
    Frame.mk (fun g=>(framePathPaid xs piece src dst internal order g).1)
      (fun g x y=>(frameFeePaid xs piece d N g x y).1)=
    Frame.render xs piece src dst internal (fun a b=>(d a b).1) N (fun i=>(order i).1) := by
  congr 1
  · funext g
    exact framePathPaid_read xs piece src dst internal order (fun x y=>(d x y).1) N g
  · funext g x y
    exact frameFeePaid_read xs piece src dst internal (fun i=>(order i).1) d N g x y

theorem terminalRenderedExamine_read (a : (Fin n⊕Fin z)≃Fin t)
    (xs : List (Fin e)) (piece : Fin e→Fin f) (src dst : Fin f→Fin n⊕Fin z)
    (internal : Fin e→Bool) (order : Fin e→List (Fin n)×ℕ) (d : Fin n→Fin n→ℕ×ℕ) (N limit : ℕ)
    (D : Diagram (Fin y) (Fin f)) (u : Fin y→Fin n⊕Fin z) (g : Adj (Fin v)) (m : Fin v→Fin n⊕Fin z) :
    (terminalExamine (ordinalPaths a (framePathPaid xs piece src dst internal order))
      (ordinalFees a (frameFeePaid xs piece d N)) D (a∘u) g (a∘m) limit).1.map Fraction.read=
    (Frame.render xs piece src dst internal (fun a b=>(d a b).1) N (fun i=>(order i).1)).verify D u g m limit := by
  rw [terminalExamine_read,ordinalFrame_read,renderedFrame_read,Frame.rename_verify]

#print axioms terminalRenderedExamine_read
end KiwiLean.R412.BitWork
