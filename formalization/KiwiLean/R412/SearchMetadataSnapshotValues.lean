import KiwiLean.R412.SearchMetadataSnapshot
/-! Correctness of the entire immutable image of an accepted raw program.
The preparation identity and a physical forest receipt pertain to the
arbitrary original serial row: no optimizer, metric witness or winning
random sample occurs in the hypotheses. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch Spread ForestMeter BitWork
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
variable (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n))
    (w:z.2.key.PreparedRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val)
    (t:TagTable z.2.key n) (base:z.2.key.Palette) (tag:∀x,(readTagAt z.2.key t base x).1=w.tag x)
    (k:ℕ) (cap:w.GroundCaps (readNameCounts rows o z w t base tag) k)
    (p:Placement H z.2.key) (scr:z.2.key.Script) (hits:List (SerialHit h (Fin n)))
local notation "IMG" => (snapshot rows o z w t base tag k cap p scr hits).1
local notation "q" => readNameCounts rows o z w t base tag
local notation "cached" => w.groundCache q k cap
theorem snapshot_columns :
    IMG.points=z.2.key.points (List.finRange n) ∧ IMG.col=w.metadataAlphabet z.2.key.standardPrint List.mem_finRange ∧
    IMG.degreeMax=Shape.PreparedRow.levelCount (b:=z.2.key) (X:=Fin n) := by
  refine ⟨cached.point_eq.trans (points_unique _ _ (List.nodup_finRange n)).dedup,
    (w.produceColumns q k cap cached).eq_order,?_⟩
  change q.levels.1-1=_
  rw [q.levelsHit,Nat.add_sub_cancel]
variable (G:SimpleGraph (Fin n)) (g:Represents (edgeVal (rowEdge rows)) G) (hg:G.Connected) (hn:2≤n)
    (F:hits=rowExpected (edgeVal (rowEdge rows)) (List.finRange n) o z)
include g hg hn F in
theorem snapshot_labels :
    let T:=w.write z.2.key.standardWords o
    IMG.labels.active=T.labels ∧
    (∀i,(flagRead IMG.labels.bits k i).1=true↔i∈T.labels) ∧
    ∀i x,(flagRead IMG.labels.point k (i,x)).1=true↔x∈T.points i := by
  let b:=z.2.key
  let banks:=fromTreePayload rows o z hits (Executable.stock h).shape.length k
  let a:=(buildAxisRows rows o z t base k).1
  let site:=fun i:w.Pins=>savedSite a (.inl o) k i.1 i.2.val
  let range:=rangeCash h (distanceCash h b.level.val z.1.val)
  have BV:=fromTreePayload_exact rows o z hits (Executable.stock h).shape.length k G g hg hn F
  have P:∀i,(site i).1=w.rowMark i:=savedSite_exact rows o z t base w tag k
  have R:range.1=Shape.PreparedRow.rangeD (b:=b) (D:=z.1.val):=rangeCash_val ..
  have XS:cached.points.1=b.points (List.finRange n):=(snapshot_columns rows o z w t base tag k cap p scr hits).1
  have LS:cached.labels.1=w.labelList b.standardWords:=cached.label_eq.trans (List.nodup_dedup _).dedup
  let member:=w.metadataMember banks.source site k range
  let inside:=w.metadataPoint banks.source banks.trees site k range
  have T:=w.labelCells_actual o List.mem_finRange cached.labels.1 LS member inside k
    (w.metadataMember_true _ _ o List.mem_finRange k range BV.1 P R)
    (w.metadataPoint_true _ _ _ o List.mem_finRange k range BV.1 BV.2 P R)
  let B:=makeLabels cached.labels.1 cached.points.1 member inside k
  change B.1.active=_ ∧ (∀i,(flagRead B.1.bits k i).1=true↔_) ∧ ∀i x,(flagRead B.1.point k (i,x)).1=true↔_
  dsimp only [B];rw [XS];exact T
include g hg hn F in
theorem snapshot_scalars :
    let b:=z.2.key;let T:=w.write b.standardWords o
    (∀i,IMG.density.read=(w.rawLabels b.standardWords o).mass i) ∧ IMG.K.read=T.K ∧
    IMG.bRat.read=(directions h:ℚ) ∧ IMG.D.read=(w.renderMenu scr).D ∧ IMG.delta.read=(w.renderMenu scr).Δ ∧
    IMG.norm.read=(1000000*(extent h:ℚ)) ∧ ∀j,(clockScale IMG.scaleBank j).1.read=T.scale j := by
  let b:=z.2.key;let T:=w.write b.standardWords o
  have X:cached.points.1=b.points (List.finRange n):=(snapshot_columns rows o z w t base tag k cap p scr hits).1
  have m:cached.points.1.length=Shape.PreparedRow.count (b:=b) (X:=Fin n):=by
    rw [X];exact listing_size _ (b.points_complete List.mem_finRange) (points_unique _ _ (List.nodup_finRange n))
  have L:=congrArg List.length (snapshot_labels rows o z w t base tag k cap p scr hits G g hg hn F).1
  refine ⟨?_,?_,(naturalWire_spec _).1,?_,w.metadata_delta scr,?_,?_⟩
  · intro i
    change (massWire cached.points.1.length).1.read=_
    rw [m];exact w.metadata_mass b.standardWords o i
  · let card:=IMG.labels.active.length
    change (wrapNatural ((baseSeeds h b.level.val cached.points.1.length z.1.val card).1.K,1)).1.read=_
    rw [m];exact w.metadataK b.standardWords o card L
  · change (naturalWire (distanceCash h b.level.val z.1.val).1).1.read=_
    rw [distanceCash_val];exact w.metadata_D scr
  · change (naturalWire (1000000*extent h)).1.read=_
    simp only [(naturalWire_spec _).1,Nat.cast_mul,Nat.cast_ofNat]
  · intro j
    change (clockScale (scaleBank (directions h) cached.points.1.length).1 j).1.read=_
    rw [m];exact w.metadataScale b.standardWords o j
#print axioms snapshot_columns
#print axioms snapshot_labels
#print axioms snapshot_scalars
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
