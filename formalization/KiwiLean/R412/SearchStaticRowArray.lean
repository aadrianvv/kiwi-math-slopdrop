import KiwiLean.R412.SearchStaticColumnArray
/-! ## SearchStaticVisitPacket -/
section
/-! Read back the size of the just-written column array, then emit the
literal original visit order for all LP constraints. No evaluation of a
source-dependent Fintype.card computation is used to size that range. -/
set_option autoImplicit false
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive StaticMeter ForestMeter
variable {h n D:ℕ} {b:Shape h} {g:Stretch.Cone.Run.Adj (Fin n)} {c:b.Clues (Fin n)}
  (w:b.PreparedRow g (List.finRange n) c D)
private theorem grown {a v:ℕ} (H:a≤v) (k:ℕ) : nameBound a k≤nameBound v k :=
  Nat.pow_le_pow_left (Nat.add_le_add_right H _) _
private theorem col_toll (base count:ℕ) : count≤base+count+2 ∧ count+1≤base+count+2 := by omega
structure VisitShipment (A:Type) (reference:List A) where
  seq : NameList A
  eq_order : seq.1=reference
  width : ℕ
  bill : nameLoad seq≤nameBound width 4096
abbrev ShippedRows := VisitShipment w.Row (w.listing b.standardPrint List.mem_finRange).visit
noncomputable def produceRows (q:w.NameCounts) (d:ℕ) (C:w.GroundCaps q d) (cache:w.GroundCache q d) (col:w.ShippedCols) : w.ShippedRows := by
  let A:=nameBound d 40;let Z:=A+col.seq.1.length+2
  have U:A≤Z:=by dsimp [Z];omega
  have dA:d≤A:=(Nat.le_add_right d 16).trans (Nat.le_self_pow (by decide : (40:ℕ)≠0) (d+16))
  letI px:Printed (b.Points (X:=Fin n)):=Printed.cover (b.points (List.finRange n)) (b.points_complete List.mem_finRange)
  letI pi':Printed w.Label:=Printed.cover (w.labelList b.standardWords) (w.ordered_label_cover b.standardPrint List.mem_finRange)
  letI pe:Printed b.Cells:=Printed.cover b.standardWords.edges b.standardWords_covers
  letI pl:Printed b.RawRays:=b.standardPrint.rays
  let rx : ReadyNames Z _ px 8:=boundNames Z 8 px cache.points cache.point_eq (cache.point_size.trans (grown U _))
  let ri : ReadyNames Z _ pi' 8:=boundNames Z 8 pi' cache.labels cache.label_eq (cache.label_size.trans (grown U _))
  let re : ReadyNames Z _ pe 8:=boundNames Z 8 pe cache.edges cache.edge_eq (cache.edge_size.trans (grown U _))
  let rl : ReadyNames Z _ pl 8:=boundNames Z 8 pl cache.rays cache.ray_eq (cache.ray_size.trans (grown U _))
  let rz : RangeWithin Z (levelCount (b:=b) (X:=Fin n)+1):=⟨q.levels,q.levelsHit,C.level.2.trans (dA.trans U),q.levelsHit ▸ C.level.1.trans (dA.trans U)⟩
  let rs (e:b.Cells) : RangeWithin Z (b.rowSteps g c D w.tag e+1):=⟨q.sites e,q.sitesHit e,(C.site e).2.trans (dA.trans U),q.sitesHit e ▸ (C.site e).1.trans (dA.trans U)⟩
  let rm : RangeWithin Z w.numCols:=⟨(col.seq.1.length,col.seq.1.length+1),col.sized,
    (col_toll A col.seq.1.length).2,col.sized.ge.trans (col_toll A col.seq.1.length).1⟩
  let run:=@alphabetRows Z (b.Points (X:=Fin n)) w.Label b.Cells b.RawRays (b.rowSteps g c D w.tag) (levelCount (b:=b) (X:=Fin n)) w.numCols px pi' pe pl rx ri re rl rz rm rs
  have ok:run.1=(w.listing b.standardPrint List.mem_finRange).visit:=@alphabetRows_order Z (b.Points (X:=Fin n)) w.Label b.Cells b.RawRays (b.rowSteps g c D w.tag) (levelCount (b:=b) (X:=Fin n)) w.numCols px pi' pe pl rx ri re rl rz rm rs
  exact ⟨run,ok,Z,@alphabetRows_cap Z (b.Points (X:=Fin n)) w.Label b.Cells b.RawRays (b.rowSteps g c D w.tag) (levelCount (b:=b) (X:=Fin n)) w.numCols px pi' pe pl rx ri re rl rz rm rs⟩
theorem physical_schema_bill (q:w.NameCounts) (d:ℕ) (C:w.GroundCaps q d) :
    let a:=w.groundCache q d C;let v:=w.produceColumns q d C a;let u:=w.produceRows q d C a v
    nameLoad v.seq≤nameBound (nameBound d 40) 4096 ∧
    nameLoad u.seq≤nameBound (nameBound d 40+v.seq.1.length+2) 4096 :=
  by
  intro a v u
  exact ⟨v.bill,u.bill⟩
theorem physical_column_visit (q:w.NameCounts) (d:ℕ) (C:w.GroundCaps q d) :
    let a:=w.groundCache q d C;let v:=w.produceColumns q d C a;let u:=w.produceRows q d C a v
    v.seq.1=w.metadataAlphabet b.standardPrint List.mem_finRange ∧
    u.seq.1=(w.listing b.standardPrint List.mem_finRange).visit :=
  by
  intro a v u
  exact ⟨v.eq_order,u.eq_order⟩
#print axioms produceRows
#print axioms physical_column_visit
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow

end


