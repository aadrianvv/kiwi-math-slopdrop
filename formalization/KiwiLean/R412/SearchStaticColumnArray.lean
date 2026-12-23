import KiwiLean.R412.SearchStaticNameCache
section
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive StaticMeter ForestMeter
variable {h n D:ℕ} {b:Shape h} {g:Stretch.Cone.Run.Adj (Fin n)} {c:b.Clues (Fin n)}
  (w:b.PreparedRow g (List.finRange n) c D)
/-- The receipt's storage does not depend on reduction of a named instance's
entire combinatorial matrix type. The actual row and its literal alphabet
are supplied transparently when this is instantiated below. -/
structure NameShipment (A:Type) (reference:List A) (count:ℕ) where
  seq : NameList A
  eq_order : seq.1=reference
  sized : seq.1.length=count
  width : ℕ
  bill : nameLoad seq≤nameBound width 4096
abbrev ShippedCols := NameShipment w.Column (w.metadataAlphabet b.standardPrint List.mem_finRange) w.numCols
def produceColumns (q:w.NameCounts) (d:ℕ) (C:w.GroundCaps q d) (cache:w.GroundCache q d) : w.ShippedCols := by
  let A:=nameBound d 40
  letI px:Printed (b.Points (X:=Fin n)):=Printed.cover (b.points (List.finRange n)) (b.points_complete List.mem_finRange)
  letI pi':Printed w.Label:=Printed.cover (w.labelList b.standardWords) (w.ordered_label_cover b.standardPrint List.mem_finRange)
  letI pe:Printed b.Cells:=Printed.cover b.standardWords.edges b.standardWords_covers
  letI : ReadyNames A _ px 8:=boundNames A 8 px cache.points cache.point_eq cache.point_size
  letI : ReadyNames A _ pi' 8:=boundNames A 8 pi' cache.labels cache.label_eq cache.label_size
  letI : ReadyNames A _ pe 8:=boundNames A 8 pe cache.edges cache.edge_eq cache.edge_size
  letI : RangeWithin A (levelCount (b:=b) (X:=Fin n)+1):=⟨q.levels,q.levelsHit,C.level.2.trans (name_center d),q.levelsHit ▸ C.level.1.trans (name_center d)⟩
  letI (e:b.Cells) : RangeWithin A (b.rowSteps g c D w.tag e+1):=⟨q.sites e,q.sitesHit e,(C.site e).2.trans (name_center d),q.sitesHit e ▸ (C.site e).1.trans (name_center d)⟩
  let run:=alphabetColumns A (b.Points (X:=Fin n)) w.Label b.Cells (b.rowSteps g c D w.tag) (levelCount (b:=b) (X:=Fin n))
  have ok:run.1=w.metadataAlphabet b.standardPrint List.mem_finRange:=alphabetColumns_order A (b.Points (X:=Fin n)) w.Label b.Cells (b.rowSteps g c D w.tag) (levelCount (b:=b) (X:=Fin n))
  exact ⟨run,ok,(congrArg List.length ok).trans (w.metadataAlphabet_spec b.standardPrint List.mem_finRange).1,A,alphabetColumns_cap A (b.Points (X:=Fin n)) w.Label b.Cells (b.rowSteps g c D w.tag) (levelCount (b:=b) (X:=Fin n))⟩
#print axioms produceColumns
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow

end


