import KiwiLean.R412.SearchMetadataNamedKeys
import KiwiLean.R412.SearchMetadataColumnSame
import KiwiLean.R412.SearchMetadataSnapshotValues
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork ForestMeter
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {b:Shape h}
  {p:Placement H b} {scr:b.Script} {I C:Type}
variable (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n))
    (w:z.2.key.PreparedRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val)
    (t:TagTable z.2.key n) (base:z.2.key.Palette) (tag:∀x,(readTagAt z.2.key t base x).1=w.tag x)
    (k:ℕ) (cap:w.GroundCaps (readNameCounts rows o z w t base tag) k)
    (p:Placement H z.2.key) (scr:z.2.key.Script) (hits:List (SerialHit h (Fin n)))
set_option quotPrecheck false
local notation "IMG" => (snapshot rows o z w t base tag k cap p scr hits).1
theorem sem_column (j:w.Column) :
    let K:=snapshot_keys rows o z w t base tag k cap p scr hits
    ((IMG).keyedColumn K (cast K.column j)).1.val=((w.listing z.2.key.standardPrint List.mem_finRange).column j).val := by
  let K:=snapshot_keys rows o z w t base tag k cap p scr hits
  let d:DecidableEq w.Column:=(IMG).keyColumnEq K
  let l:=w.metadataAlphabet z.2.key.standardPrint List.mem_finRange
  have E:((IMG).keyedColumn K (cast K.column j)).1.val=(@scanIdx _ d j k (IMG).col).1:=
    ((IMG).keyed_reads K j (old:=d)).trans (@scanIdx_val _ d j k _).symm
  have L:(IMG).col=l:=(snapshot_columns rows o z w t base tag k cap p scr hits).2.1
  have J:=congrArg (fun v:List w.Column=>(@scanIdx _ d j k v).1) L
  exact E.trans (J.trans ((w.columnScan_other d j k l).trans ((w.metadataAlphabet_spec z.2.key.standardPrint List.mem_finRange).2 j k)))
#print axioms sem_column
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end
