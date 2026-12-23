import KiwiLean.R412.SearchStaticLiveLabels
import KiwiLean.R412.SearchMetadataBank
import KiwiLean.R412.SearchMetadataHostObservers
import KiwiLean.R412.SearchMetadataAccessorCore
/-! Bind every sparse LP test to explicit source/ordinal-tree stores, two
natural signed halves, scanned coloured points and actual finite host chart
advice. No LP test predicate, sparse entry or feasible row is input. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 440000
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Markers Stretch.Cone.Run Spread StaticMeter ForestMeter SparseMeter
variable {X:Type} [Fintype X] [DecidableEq X] {h D:ℕ} {b:Shape h} {g:Adj X}
  {xs:List X} {c:b.Clues X} (w:b.PreparedRow g xs c D)
structure LPDesk where
  edge : EdgeQ (b.Points (X:=X))
  colour : b.Points (X:=X)→b.Palette×ℕ
  radial : b.Cells→b.Points (X:=X)→Half×ℕ
  mark : w.Pins→b.Points (X:=X)×ℕ
  src : StoreHere (b:=b) (X:=X)
  trees : TreeId (b:=b) (X:=X)→StoreHere (b:=b) (X:=X)×ℕ
  rawLabels : List w.Label
  nodes : List b.Nodes
  edges : List b.Cells
  d : ℕ
  range : ℕ×ℕ
  width : ℕ
structure LPDesk.Exact (v:w.LPDesk) (o:X) : Prop where
  graph : ∀x y,(v.edge x y).1=b.augmented g c x y
  colour : ∀x,(v.colour x).1=w.tag x
  radial : ∀e x,(v.radial e x).1.read=w.feed e x
  marks : ∀j,(v.mark j).1=w.rowMark j
  source : v.src=(rowBank (b:=b) (g:=g) (c:=c) (xs:=xs) o).source.1
  trees : ∀j,(v.trees j).1=((rowBank (b:=b) (g:=g) (c:=c) (xs:=xs) o).trees[j.val]).1
  labels : v.rawLabels=w.labelList b.standardWords
  nodes : ∀z,z∈v.nodes
  edges : ∀e,e∈v.edges
  distance : v.d=stepD (b:=b) (D:=D)
  range : v.range.1=rangeD (b:=b) (D:=D)
def LPDesk.keep (v:w.LPDesk) := w.metadataMember v.src v.mark v.width v.range
def LPDesk.point (v:w.LPDesk) := w.metadataPoint v.src v.trees v.mark v.width v.range
def LPDesk.supp (v:w.LPDesk) (a:b.Cells) (x:b.Points (X:=X)) := b.supportRead v.colour a x v.width
def LPDesk.kept (v:w.LPDesk) := selectLive v.width (v.keep w) v.rawLabels
noncomputable def LPDesk.ports (v:w.LPDesk) (o:X) :
    Ports (b.Points (X:=X)) w.Label b.Cells b.RawRays (b.rowSteps g c D w.tag) where
  graph:=v.edge
  paired:=b.pairRead v.edge v.colour v.width
  tied:=b.tiedRead v.nodes v.edges v.radial v.colour (20*v.d) v.width
  ordered:=b.orderRead v.radial (20*v.d) v.width
  live:=ticketLive (v.keep w) (v.point w) (v.supp w)
  site:=fun e j=>v.mark ⟨e,j⟩
  route:=b.localRouteRead v.colour v.width
  pieces:=b.localRead o b.localBook v.colour v.width
  labels:=(v.kept w).1
  anchor:=fun i=>(i.2.2,v.width+3)
theorem kept_exact (v:w.LPDesk) (o:X) (hx:∀x,x∈xs) (V:v.Exact w o) :
    (v.kept w).1=(w.write b.standardWords o).labels := by
  rw [LPDesk.kept,selectLive_val,V.labels]
  change List.filter _ _=List.filter _ _
  apply congrArg (fun (f:w.Label→Bool)=>(w.labelList b.standardWords).filter f)
  funext i;apply Bool.eq_iff_iff.mpr
  rw [show (v.keep w i).1=true ↔ i∈(w.write b.standardWords o).labels from
    w.metadataMember_true v.src v.mark o hx v.width v.range V.source V.marks V.range i]
  exact List.mem_filter.trans (and_iff_right (w.label_cover hx i))
theorem actual_sparse_ports (v:w.LPDesk) (o:X) (hx:∀x,x∈xs) (V:v.Exact w o) :
    Truth (v.ports w o) (w.write b.standardWords o) := by
  let T:=w.write b.standardWords o
  have C:(fun z=>(v.colour z).1)=w.tag:=funext V.colour
  have M (i:w.Label) : (v.keep w i).1=true ↔i∈T.labels:=
    w.metadataMember_true v.src v.mark o hx v.width v.range V.source V.marks V.range i
  have P (i:w.Label) (x:b.Points (X:=X)) : (v.point w i x).1=true ↔x∈T.points i:=
    w.metadataPoint_true v.src v.trees v.mark o hx v.width v.range V.source V.trees V.marks V.range i x
  have S (a:b.Cells) (x:b.Points (X:=X)) : (v.supp w a x).1=true ↔x∈T.support a:=by
    change (b.supportRead v.colour a x v.width).1=true ↔x∈b.maskFrom w.tag a
    rw [b.supportRead_true,C]
  have A:=ticketLive_val T (v.keep w) (v.point w) (v.supp w) M P S
  refine ⟨V.graph,fun e x y=>w.metadata_paired v.edge v.colour V.graph V.colour v.width e x y,?_,?_,
    fun t=>(A t).1,fun e t=>(A t).2 e,fun e j=>V.marks ⟨e,j⟩,?_,?_,w.kept_exact v o hx V,fun _=>rfl⟩
  · intro e x y;change (b.tiedRead _ _ _ _ (20*v.d) _ e x y).1=_
    rw [V.distance];exact w.metadata_tied v.nodes v.edges v.radial v.colour V.nodes V.edges V.radial V.colour v.width e x y
  · intro e x y;change (b.orderRead _ (20*v.d) _ e x y).1=_
    rw [V.distance];exact w.metadata_ordered v.radial V.radial v.width e x y
  · intro x y l;change (b.localRouteRead _ _ x y l).1=b.routeRead w.tag x y l
    rw [b.localRouteRead_val,C]
  · intro x y l _;change (b.localRead _ _ _ _ x y l).1=partsList (b.standardWords.parts w.tag x y l)
    rw [b.localRead_val,C];exact b.part_order_exact w.tag x y l
#print axioms kept_exact
#print axioms actual_sparse_ports
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
