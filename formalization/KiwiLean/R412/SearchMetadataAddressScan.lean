import KiwiLean.R412.SearchMetadataAlphabetExact
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Markers Stretch.Cone.Run Spread
variable {X V E : Type} [Fintype X] [DecidableEq X] {H : Diagram V E} {h D : ℕ} {b : Shape h} {g : Adj X}
  {xs : List X} {c : b.Clues X} (w : b.PreparedRow g xs c D)

/-- Need no proof that an opaque query is already in bounds; all queries are
physical names in the alphabet. The proof field converts the integer found
by the scan to a finite address; it performs no runtime search. -/
def metadataAddress (p : b.HostPrint) (hx : ∀x,x∈xs) (c : ℕ) (k : w.Column) : Fin w.numCols×ℕ :=
  let v:=w.metadataColumnScan k c (w.metadataAlphabet p hx)
  (⟨v.1,by
     exact ((w.metadataAlphabet_spec p hx).2 k c).trans_lt ((w.listing p hx).column k).isLt⟩,v.2+3)

theorem metadataAddress_spec (p : b.HostPrint) (hx : ∀x,x∈xs) (c : ℕ) (k : w.Column) :
    (w.metadataAddress p hx c k).1=(w.listing p hx).column k ∧
    (w.metadataAddress p hx c k).2≤1+w.numCols*(c+4)+3 := by
  constructor
  · apply Fin.ext
    exact (w.metadataAlphabet_spec p hx).2 k c
  · exact Nat.add_le_add_right ((w.metadataColumnScan_work k c _).trans_eq
      (by rw [(w.metadataAlphabet_spec p hx).1])) 3


end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
