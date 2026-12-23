import KiwiLean.R412.SearchStaticRowArray
/-! ## SearchStaticColumnReader -/
section
/-! Read any compound numeric-address request from the generated column
deck. The bound proof does not choose the ordinal; its word is the result
of a genuine scan of all preceding names. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive StaticMeter ForestMeter SparseMeter
variable {h n D:ℕ} {b:Shape h} {g:Stretch.Cone.Run.Adj (Fin n)} {c:b.Clues (Fin n)}
  (w:b.PreparedRow g (List.finRange n) c D)
noncomputable def ShippedCols.address (v:w.ShippedCols) (width:ℕ) (k:w.Column) : Ref w.numCols:=by
  let r:=w.metadataColumnScan k width v.seq.1
  have E:r.1=((w.listing b.standardPrint List.mem_finRange).column k).val:=by
    change (w.metadataColumnScan k width v.seq.1).1=_
    rw [v.eq_order];exact (w.metadataAlphabet_spec b.standardPrint List.mem_finRange).2 k width
  exact (⟨r.1,E.trans_lt ((w.listing b.standardPrint List.mem_finRange).column k).isLt⟩,r.2)
theorem address_read (v:w.ShippedCols) (width:ℕ) (k:w.Column) :
    (v.address w width k).1=(w.listing b.standardPrint List.mem_finRange).column k := by
  apply Fin.ext;change (w.metadataColumnScan k width v.seq.1).1=_
  rw [v.eq_order];exact (w.metadataAlphabet_spec b.standardPrint List.mem_finRange).2 k width
theorem address_fee (v:w.ShippedCols) (width:ℕ) (k:w.Column) :
    (v.address w width k).2≤1+v.seq.1.length*(width+4):=
  w.metadataColumnScan_work k width v.seq.1
#print axioms address_read
#print axioms address_fee
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
end
