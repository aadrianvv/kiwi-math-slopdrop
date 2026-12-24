import KiwiLean.R412.SearchMetadataAddressBook
import KiwiLean.R412.SearchRawDeck
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Markers Stretch.Cone.Run Spread
variable {X V E : Type} [Fintype X] [DecidableEq X] {H : Diagram V E} {h D : ℕ} {b : Shape h} {g : Adj X}
  {xs : List X} {c : b.Clues X} (w : b.PreparedRow g xs c D)

variable [Nonempty b.Cells]
theorem metadata_clock_base (p : Placement H b) (scr : b.Script) (o : X) (hx : ∀x,x∈xs)
    (t : ℕ) (j : Fin (levelCount (b:=b) (X:=X)+1)) (x y : b.Points (X:=X)) :
    (w.metadataBase b.standardPrint hx t j x y).1=(w.toCode p scr o hx).scales.coor.base j x y := by
  unfold metadataBase
  rw [(w.metadataAddress_spec b.standardPrint hx t _).1]
  change _=(w.listing b.standardPrint hx).column (.inl (.inl (.inl (⟨min j _,_⟩,x,y))))
  simp only [min_eq_left (Nat.le_of_lt_succ j.isLt)]

theorem metadata_clock_extra (p : Placement H b) (scr : b.Script) (o : X) (hx : ∀x,x∈xs)
    (t : ℕ) (j i : Fin (levelCount (b:=b) (X:=X)+1)) (z x y : b.Points (X:=X)) :
    (w.metadataExtra b.standardPrint hx t j i z x y).1=(w.toCode p scr o hx).scales.coor.extra j i z x y := by
  unfold metadataExtra
  rw [(w.metadataAddress_spec b.standardPrint hx t _).1]
  change _=(w.listing b.standardPrint hx).column (.inl (.inl (.inr (⟨min j _,_⟩,⟨min i _,_⟩,z,x,y))))
  simp only [min_eq_left (Nat.le_of_lt_succ j.isLt),min_eq_left (Nat.le_of_lt_succ i.isLt)]

theorem metadata_strip_index (p : Placement H b) (scr : b.Script) (o : X) (hx : ∀x,x∈xs)
    (t : ℕ) (j : Fin (levelCount (b:=b) (X:=X)+1)) (e : b.Cells)
    (a : RulerIndex (b.Points (X:=X)) w.Label (b.rowSteps g c D w.tag e)) :
    (w.metadataStrip b.standardPrint hx t j e a).1=(w.toCode p scr o hx).scales.columns j e a :=
  (w.metadataAddress_spec b.standardPrint hx t _).1

#print axioms metadata_clock_base
#print axioms metadata_clock_extra
#print axioms metadata_strip_index
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
