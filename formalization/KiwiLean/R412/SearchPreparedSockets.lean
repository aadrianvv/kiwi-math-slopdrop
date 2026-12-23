import KiwiLean.R412.SearchRawOutput
import KiwiLean.R412.SearchSocketValue
import KiwiLean.R412.HostLayout

/-! On a correctly decoded incidence row the linkage can be installed
using literally the stored embedding, the stored gaps and the stored
fresh identifiers. No change of the final output vertex type is needed. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 100000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Stretch.Cone.Run
variable {X V₀ E₀ : Type} {H₀ : Diagram V₀ E₀} [Fintype X] [DecidableEq X]
  {h D : ℕ} {b : Shape h} {g : Adj X} {xs : List X} {c : b.Clues X}
  (w : b.PreparedRow g xs c D) (o : X) (p : Placement H₀ b)
  {C : (w.scheme o).Catalogue} {N : C.Junctions} (Q : ∀ e,N.Road e)
  (ports : ∀ e x,b.portBit e x=true ↔ N.onPort e x)
  (ends : ∀ e,(Q e).internal=b.junctionBit (b.ruledTo e))

include Q ports in
private theorem first_joint (e : b.Cells) : b.skeleton.junction (b.skeleton.src e) := by
  have H := (ports e _).mpr (Q e).start
  change b.portBit (X := X) e (.inr (b.skeleton.src e))=true at H
  exact (b.junctionBit_exact _).mp (Bool.and_eq_true_iff.mp H).1

include ports ends in
def installedLinkage : Scheme.Catalogue.Junctions.Linkage Q H₀ p.Y p.Fresh where
  split := p.split
  flip := p.flip
  sockets := {
    vertex := p.onSource
    piece := p.install.edge
    first := fun e => p.printed_src e (first_joint w o Q ports e)
    last := fun e h => p.printed_dst e ((b.junctionBit_exact _).mp ((ends e).symm.trans h))
    tip := fun e h => by
      rw [←p.install.dst]
      apply p.at_unused
      exact fun he => h ((ends e).trans ((b.junctionBit_exact _).mpr he))
    ports := fun x => (p.source_vertices x).trans (exists_congr fun e => ports e x)
    unused := fun z => ⟨z.val,p.unused_symbol _ z.property⟩ }

#print axioms installedLinkage
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
