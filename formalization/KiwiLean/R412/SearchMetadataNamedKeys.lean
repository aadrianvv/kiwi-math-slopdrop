import KiwiLean.R412.SearchMetadataImageKeys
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
private theorem firsts_whole {A B:Type} (l:List A) (f:A→B×ℕ) :
    (ForestMeter.wholeList f l).1.map Prod.fst=l := by
  rw [ForestMeter.wholeList_val,List.map_map];exact congrFun List.map_id_fun l
theorem snapshot_keys : (IMG).Keys := by
  let b:=z.2.key
  have R:(IMG).rank=b.rowSteps (edgeVal (rowEdge rows)) (clues o z.2) z.1.val w.tag:=
    funext (savedCount_exact rows o z t base w tag k)
  have T:=snapshot_columns rows o z w t base tag k cap p scr hits
  have F:(IMG).points.length=Shape.PreparedRow.count (b:=b) (X:=Fin n):=by
    rw [T.1];exact listing_size _ (b.points_complete List.mem_finRange) (points_unique _ _ (List.nodup_finRange n))
  let cache:=w.groundCache (readNameCounts rows o z w t base tag) k cap
  have L:(IMG).labels.bits.map Prod.fst=cache.labels.1:=firsts_whole _ _
  have A:(IMG).axes.map Prod.fst=b.standardWords.edges:=firsts_whole _ _
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact (congrArg₂ (fun (t:b.Cells→ℕ) (u:ℕ)=>((Σ e:b.Cells,Fin (t e+1)) × Fin (u^2) × b.Points (X:=Fin n))) R F).symm
  · exact (congrArg₂ (RawMatrix.Columns (b.Points (X:=Fin n)) w.Label) R T.2.2).symm
  · intro j;apply (congrArg (fun l:List w.Column => j∈l) T.2.1).mpr
    let _ : Printed (b.Points (X:=Fin n)):=Printed.cover (b.points (List.finRange n)) (b.points_complete List.mem_finRange)
    let _ : Printed w.Label:=Printed.cover (w.labelList b.standardPrint.word) (w.ordered_label_cover b.standardPrint List.mem_finRange)
    let _ : Printed b.Cells:=Printed.cover b.standardPrint.word.edges b.standardPrint.everyEdge
    exact Printed.mem j
  · rw [T.1];exact ⟨points_unique _ _ (List.nodup_finRange n),b.points_complete List.mem_finRange⟩
  · rw [L,cache.label_eq];exact ⟨List.nodup_dedup _,fun i=>List.mem_dedup.mpr (w.label_cover List.mem_finRange i)⟩
  · rw [A];exact ⟨Finset.nodup_toList _,b.standardWords_covers⟩
#print axioms snapshot_keys
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end
