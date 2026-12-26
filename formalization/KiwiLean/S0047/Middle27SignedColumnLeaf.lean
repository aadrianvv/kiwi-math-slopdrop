import KiwiLean.S0047.Middle27SlimTurn
import KiwiLean.S0047.SignedShapeSemigroup
import KiwiLean.S0047.SignMultiplicityLocation
namespace KiwiLean.S0047.FiniteCore.Slim27.SignedPacket
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
/-- The diagonal parity identity, not a sum over partitions, prices the literal
sign Specht for every nonempty self-conjugate source. -/
theorem signed_column (s : List ℕ) (n : ℕ) (p : Bool) (hc : ShortTurn s s)
    (sz : s.sum=n) (nh : 0<n) (par : signFlip (rowsShape s)=p) :
    Occurs (rowsShape s) (columnShape [n]) p := by
  have C : (rowsShape s).card = n := by rw [rowsShape,card_transpose,columnShape_card,sz]
  have F : (columnShape [n]).card = n := by simp [columnShape_card]
  let a := canonicalTableau _ C
  let t := canonicalTableau _ F
  have one : (columnShape [n]).rowLen 0 = 1 := by simp [columnShape_rowLen,nh]
  apply Occurs.from_one a t
  have h := (self_conjugate_sign_location (source_turn (short_turn hc)) a t one).1
  rw [par] at h
  omega

#print axioms signed_column
end
end KiwiLean.S0047.FiniteCore.Slim27.SignedPacket
