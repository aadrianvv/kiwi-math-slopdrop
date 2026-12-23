import KiwiLean.R412.SearchMetadataNamedKeys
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
/-- Agreement at EVERY actual LP column, not just at a valid face. No
costly reindexing of an ordinal or list occurs in the observer. -/
theorem sem_column (j:w.Column) :
    let K:=snapshot_keys rows o z w t base tag k cap p scr hits
    ((IMG).keyedColumn K (cast K.column j)).1.val=((w.listing z.2.key.standardPrint List.mem_finRange).column j).val := by
  classical
  let K:=snapshot_keys rows o z w t base tag k cap p scr hits
  have T:=(snapshot_columns rows o z w t base tag k cap p scr hits).2.1
  let old:DecidableEq w.Column:=(IMG).keyColumnEq K
  have E:=(IMG).keyed_reads K j (old:=old)
  refine E.trans ((congrArg (fun l:List w.Column=>@List.idxOf _ (@instBEqOfDecidableEq _ old) j l) T).trans ?_)
  exact ((@scanIdx_val _ old j k _).symm.trans (by
    have H:=(w.metadataAlphabet_spec z.2.key.standardPrint List.mem_finRange).2 j k
    exact (congrArg (fun d=>(@scanIdx _ d j k (w.metadataAlphabet z.2.key.standardPrint List.mem_finRange)).1)
      (Subsingleton.elim old _)).trans H))
private theorem cast_payload_point {A B U V X:Type} (t:A=B) (u:U=V)
    (e:(A×U×X)=(B×V×X)) (x:A×U×X) : (cast e x).2.2=x.2.2 := by cases t;cases u;rfl
theorem sem_anchor (i:w.Label) :
    let K:=snapshot_keys rows o z w t base tag k cap p scr hits
    ((IMG).keyAnchor K i).1=i.2.2 := by
  let b:=z.2.key
  have P:(IMG).rank=b.rowSteps (edgeVal (rowEdge rows)) (clues o z.2) z.1.val w.tag:=
    funext (savedCount_exact rows o z t base w tag k)
  have R:(IMG).points.length=Shape.PreparedRow.count (b:=b) (X:=Fin n):=by
    rw [(snapshot_columns rows o z w t base tag k cap p scr hits).1]
    exact listing_size _ (b.points_complete List.mem_finRange) (points_unique _ _ (List.nodup_finRange n))
  exact cast_payload_point (congrArg (fun f:b.Cells→ℕ => (e:b.Cells)×Fin (f e+1)) P.symm)
    (congrArg (fun m:ℕ=>Fin (m^2)) R.symm) _ i
#print axioms sem_column
#print axioms sem_anchor
#print axioms snapshot_keys
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end
