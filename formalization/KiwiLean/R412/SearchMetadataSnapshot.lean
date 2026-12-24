import KiwiLean.R412.SearchMetadataChartFields
import KiwiLean.R412.SearchMetadataBoardBind
import KiwiLean.R412.SearchMetadataPhysicalRails
import KiwiLean.R412.SearchMetadataLabelDeck
import KiwiLean.R412.SearchMetadataScale
import KiwiLean.R412.SearchMetadataDrawing
import KiwiLean.R412.SearchStaticPayloadBank
import KiwiLean.R412.SearchStaticColumnArray
import KiwiLean.R412.SearchStaticNameCounts
import KiwiLean.R412.SearchStaticCash
/-! One immutable source-specific render/clock image. It is constructed
from the actual graph table, raw candidate, tag record and emitted forest
before y, any trial tape, or any adaptive clock iteration. All row-specific
collections are explicit lists; the only non-source tables are fixed
host advice (panel/placement/leg templates). -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch Spread ForestMeter BitWork
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
structure Snapshot (b:Shape h) (I C:Type) (p:Placement H b) (scr:b.Script) (n:ℕ) where
  points:List (b.Points (X:=Fin n))
  source:ForestRead.Store (b.Points (X:=Fin n))
  col:List C
  tags:TagTable b n
  tagBase:b.Palette
  axes:List (b.Cells×FrozenAxis (b.Points (X:=Fin n)))
  rulers:List (b.Cells×Option (b.Nodes×b.Nodes))
  guards:Shape.GuardDesk b.Cells (b.Points (X:=Fin n))
  board:b.FrozenBoard (Fin n)
  labels:LabelBits I (b.Points (X:=Fin n))
  scaleBank:List Word
  degreeMax:ℕ
  density : Fraction
  K : Fraction
  bRat : Fraction
  D : Fraction
  delta : Fraction
  norm : Fraction
  panel:List (Fin scr.1.val × Option (b.Palette × FormBox b.Cells))
  sockets:p.SocketDeck
  width:ℕ
variable (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n))
    (w:z.2.key.PreparedRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val)
    (t:TagTable z.2.key n) (base:z.2.key.Palette) (tag:∀x,(readTagAt z.2.key t base x).1=w.tag x)
    (k:ℕ) (cap:w.GroundCaps (readNameCounts rows o z w t base tag) k)
noncomputable def snapshot (p:Placement H z.2.key) (scr:z.2.key.Script) (hits:List (SerialHit h (Fin n))):
    Snapshot z.2.key w.Label w.Column p scr n×ℕ := by
  let b:=z.2.key;let q:=readNameCounts rows o z w t base tag
  let cache:=w.groundCache q k cap;let col:=w.produceColumns q k cap cache
  let xs:=cache.points.1;let tree:=fromTreePayload rows o z hits (Executable.stock h).shape.length k
  let reg:=buildAxisRows rows o z t base k
  let rad:=savedRad reg.1 k
  let site:=fun i:w.Pins=>savedSite reg.1 (.inl o) k i.1 i.2.val
  let readT:=readTagAt b t base
  let d:=distanceCash h b.level.val z.1.val;let radius:=rangeCash h d
  let guardD:=unaryMul 20000 d.1
  let tabs:=b.guardDesk cache.edges.1 xs rad readT cache.rays.1 guardD.1 k
  let edgeBoard:=b.boardDeck o b.boardBook readT rad guardD.1 k xs
  let labels:=makeLabels cache.labels.1 xs (w.metadataMember tree.source site k radius)
    (w.metadataPoint tree.source tree.trees site k radius) k
  let m:=xs.length;let s:=scaleBank (directions h) m
  let seeds:=baseSeeds h b.level.val m z.1.val labels.1.active.length
  let K:=wrapNatural (seeds.1.K,1);let bb:=naturalWire (directions h)
  let dw:=naturalWire d.1;let delta:=naturalWire (extent h);let norm:=naturalWire (1000000*extent h)
  let mass:=massWire m;let levels:=q.levels
  let img:Snapshot b w.Label w.Column p scr n:=
    ⟨xs,tree.source,col.seq.1,t,base,reg.1,b.ruleEnds,tabs.1,edgeBoard.1,labels.1,s.1,levels.1-1,mass.1,K.1,bb.1,
     dw.1,delta.1,norm.1,panelTable scr,p.socketDeck,k⟩
  let fee:=cache.points.2+cache.edges.2+cache.rays.2+cache.labels.2+col.seq.2+tree.fee+reg.2+
    d.2+radius.2+guardD.2+tabs.2+edgeBoard.2+labels.2+m+s.2+seeds.2+K.2+bb.2+dw.2+
    delta.2+norm.2+mass.2+levels.2+labels.1.active.length+35
  exact (img,fee)
#print axioms snapshot
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
