import KiwiLean.R412.SearchMetadataAddressScan
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Markers Stretch.Cone.Run Spread
variable {X V E : Type} [Fintype X] [DecidableEq X] {H : Diagram V E} {h D : ℕ} {b : Shape h} {g : Adj X}
  {xs : List X} {c : b.Clues X} (w : b.PreparedRow g xs c D)

def metadataBase (p : b.HostPrint) (hx : ∀x,x∈xs) (c : ℕ)
    (j : Fin (levelCount (b:=b) (X:=X)+1)) (x y : b.Points (X:=X)) :=
  w.metadataAddress p hx c (.inl (.inl (.inl (j,x,y))))
def metadataExtra (p : b.HostPrint) (hx : ∀x,x∈xs) (c : ℕ)
    (j i : Fin (levelCount (b:=b) (X:=X)+1)) (z x y : b.Points (X:=X)) :=
  w.metadataAddress p hx c (.inl (.inl (.inr (j,i,z,x,y))))
def metadataStrip (p : b.HostPrint) (hx : ∀x,x∈xs) (t : ℕ)
    (j : Fin (levelCount (b:=b) (X:=X)+1)) (e : b.Cells)
    (a : RulerIndex (b.Points (X:=X)) w.Label (b.rowSteps g c D w.tag e)) :=
  w.metadataAddress p hx t (.inr (j,⟨e,a⟩))


#print axioms metadataAlphabet_spec
#print axioms metadataAddress_spec
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
