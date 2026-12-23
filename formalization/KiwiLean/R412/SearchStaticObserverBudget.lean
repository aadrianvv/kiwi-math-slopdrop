import KiwiLean.R412.SearchStaticSourcedPorts
import KiwiLean.R412.SearchMetadataHostObservers
/-! An explicit common finite bill for every actual sparse observer.
Ticket tests use the baked distances, tied tests scan all host junctions
and edges, and route records are copied with their actual length. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Markers Stretch.Cone.Run Spread StaticMeter ForestMeter SparseMeter
variable {X:Type} [Fintype X] [DecidableEq X] {h D:ℕ} {b:Shape h} {g:Adj X}
  {xs:List X} {c:b.Clues X} (w:b.PreparedRow g xs c D)
structure InputBounds (v:w.LPDesk) (r:ℕ) : Prop where
  width : v.width≤r
  step : v.d≤r
  range : v.range.2≤r
  labels : v.rawLabels.length≤r
  points : (b.points xs).length≤r
  nodes : v.nodes.length≤r
  edges : v.edges.length≤r
  shelf : localShelf h≤r
  graph : ∀x y,(v.edge x y).2≤r
  colour : ∀x,(v.colour x).2≤r
  signed : ∀a x,(v.radial a x).1.cap≤r
  radial : ∀a x,(v.radial a x).2≤r
  mark : ∀j,(v.mark j).2≤r
  srcLen : v.src.length≤r
  treeLen : ∀j,(v.trees j).1.length≤r
  srcRead : ∀x y,ForestRead.read v.src x y≤r
  treeRead : ∀j x y,ForestRead.read (v.trees j).1 x y≤r
  treeFee : ∀j,(v.trees j).2≤r
def memberToll (r:ℕ) := r+bankQueryFee r r r+(2*r+1)+r+4
def pointToll (r:ℕ) := let a:=bankQueryFee r r r;let q:=equalBill r a
  r+r+(q+(r*(q+a+(2*r+1)+4+2)+1)+3)+r+4
def observerToll (r:ℕ) :=
  let strict:=strictBill (20*r) r r;let rigid:=rigidBill r (20*r) r r r r
  let t:=memberToll r+pointToll r+(r+2*r+5)
  r+(r+r+r+4*r+7)+(r*(rigid+rigid+3+3)+2)+(strict+2*r+5)+(5*t+12)+
    (r+r+2*r+6)+(r+(3*r+1)*(r+1)+(4*r+1)*(r+1)+4+6)+(r+3)
theorem bound_member (v:w.LPDesk) (r:ℕ) (H:w.InputBounds v r) (i:w.Label) :
    (v.keep w i).2≤memberToll r := by
  apply (w.metadataMember_work v.src v.mark v.width r r r v.range H.srcLen H.srcRead H.mark i).trans
  unfold memberToll bankQueryFee;gcongr <;> first | exact H.width | exact H.range
theorem bound_point (v:w.LPDesk) (r:ℕ) (H:w.InputBounds v r) (i:w.Label) (x:b.Points (X:=X)) :
    (v.point w i x).2≤pointToll r := by
  apply (w.metadataPoint_work v.src v.trees v.mark v.width r r r r v.range H.srcLen H.treeLen H.srcRead H.treeRead H.mark H.treeFee i x).trans
  dsimp only [pointToll,bankQueryFee,equalBill];gcongr <;> first | exact H.width | exact H.points | exact H.range
omit [Fintype X] [DecidableEq X] in
private theorem local_len (o:X) (t:b.Points (X:=X)→b.Palette×ℕ) (k:ℕ) (x y:b.Points (X:=X)) (l:Option b.RawRays) :
    (b.localRead o b.localBook t k x y l).1.length≤(b.localRead o b.localBook t k x y l).2 := by
  let u:=pegRead [] ((t x).1,b.token false x,b.token true y,l) b.localBook
  change (b.spliceWords o x y u.1 k).1.length≤(t x).2+u.2*(k+1)+(b.spliceWords o x y u.1 k).2+6
  rw [b.spliceWords_ticks];simp only [spliceWords,mapRecords_val,List.length_map]
  have C:4*u.1.length+1≤(4*u.1.length+1)*(k+1):=Nat.le_mul_of_pos_right _ (by omega)
  omega
theorem observer_caps (v:w.LPDesk) (o:X) (r:ℕ) (H:w.InputBounds v r) :
    Caps (v.ports w o) (observerToll r) := by
  let a:=strictBill (20*r) r r;let b':=rigidBill r (20*r) r r r r
  let t:=memberToll r+pointToll r+(r+2*r+5)
  let m:=r+(3*r+1)*(r+1)+(4*r+1)*(r+1)+4+6
  have B:observerToll r = r+(r+r+r+4*r+7)+(r*(b'+b'+3+3)+2)+(a+2*r+5)+(5*t+12)+(r+r+2*r+6)+m+(r+3):=rfl
  have mark:=H.mark;have width:=H.width
  have SP (e:b.Cells) (x:b.Points (X:=X)):(v.supp w e x).2≤r+2*r+5:=by
    change (v.colour x).2+2*v.width+5≤_;gcongr;exact H.colour x
  constructor
  · intro x y;exact (H.graph x y).trans (by omega)
  · intro e x y;apply (b.pairRead_cost v.edge v.colour v.width r r H.colour H.graph e x y).trans;omega
  · intro e x y;apply (b.tiedRead_cost v.nodes v.edges v.radial v.colour (20*v.d) v.width r r r H.signed H.radial H.colour e x y).trans
    apply le_trans _ (show r*(b'+b'+3+3)+2≤observerToll r by omega)
    dsimp [b',rigidBill,strictBill];gcongr <;> first | exact H.nodes | exact H.edges | exact H.step
  · intro e x y;apply (b.orderRead_cost v.radial (20*v.d) v.width r r H.signed H.radial e x y).trans
    apply le_trans _ (show a+2*r+5≤observerToll r by omega)
    dsimp [a,strictBill];gcongr <;> exact H.step
  · intro e q
    apply (ticketLive_work (v.keep w) (v.point w) (v.supp w) t (fun i=>(w.bound_member v r H i).trans (by dsimp [t];omega))
      (fun i x=>(w.bound_point v r H i x).trans (by dsimp [t];omega))
      (fun a x=>(SP a x).trans (by dsimp [t];omega)) e q).trans;omega
  · intro e j;exact (mark ⟨e,j⟩).trans (by omega)
  · intro x y l;change (v.colour x).2+(v.colour y).2+2*v.width+6≤_
    have U:=H.colour x;have Z:=H.colour y;omega
  · intro x y l _
    have P: (b.localRead o b.localBook v.colour v.width x y l).2≤m:=
      (b.localRead_work o v.colour v.width r H.colour x y l).trans (by dsimp [m];gcongr <;> exact H.shelf)
    exact ⟨(local_len o v.colour v.width x y l).trans (P.trans (by omega)),P.trans (by omega)⟩
  · have L:=List.length_filter_le (fun i=>(v.keep w i).1) v.rawLabels
    change (selectLive _ _ _).1.length≤_;rw [selectLive_val];have u:=H.labels;omega
  · intro i;change v.width+3≤_;omega
#print axioms observer_caps
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow

