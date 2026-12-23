import KiwiLean.R412.SearchRawOutput
import KiwiLean.R412.SearchForestPegWords

/-! Stored socket/split/junction dictionaries. Every non-source index and
all returned label comparisons are fixed by the host advice. Uniformity
uses the actual decoded placement, never a specially chosen good one. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 260000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open ForestMeter
variable {A B:Type}
noncomputable def hostRows [Fintype A] (f:A→B) : List (A×Option B):=
  Finset.univ.toList.map (fun k=>(k,some (f k)))
def hostQuery [DecidableEq A] (cells:List (A×Option B)) (a:A) := pegRead none a cells
theorem hostQuery_read [Fintype A] [DecidableEq A] (f:A→B) (a:A) :
    (hostQuery (hostRows f) a).1=some (f a) :=
  pegRead_on none (fun k=>some (f k)) _ a (Finset.mem_toList.mpr (Finset.mem_univ _))
theorem hostQuery_cost [Fintype A] [DecidableEq A] (f:A→B) (a:A) :
    (hostQuery (hostRows f) a).2≤3*Fintype.card A+1 := by
  simpa only [hostRows,List.length_map,Finset.length_toList,Finset.card_univ] using pegRead_work none a (hostRows f)
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
namespace KiwiLean.R412.Routing.Diagram.Search.Placement
open StaticMeter
open scoped Classical
noncomputable section
variable {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {h:ℕ} {b:Shape h} (p:Placement H b)
/-- This is finite before the source graph is known. The constructor
below binds every typed field to materialized rows of this one finite table. -/
structure SocketDeck where
  port:List ((b.Cells×b.Nodes)×Option Bool)
  closed:List (b.Cells×Option Bool)
  piece:List (b.Cells×Option p.split.Gap)
  mark:List (p.Y×Option (b.Nodes ⊕ p.Fresh))
  ends:List (p.split.Gap×Option (p.Y×p.Y))
  gap:List (p.split.Gap×Option ((b.Nodes⊕p.Fresh)×(b.Nodes⊕p.Fresh)))
  flip:List (p.split.Gap×Option Bool)
  inner:List (E×Option (List p.Y))
  vertex:List (V×Option p.Y)
def socketDeck : p.SocketDeck :=
  let s:=Shape.PreparedRow.standardSockets p
  let d:=p.split.diagram.turn p.flip
  ⟨hostRows (fun u:b.Cells×b.Nodes=>s.peg u.1 u.2),hostRows s.closed,
   hostRows (fun e=>p.install.edge e),hostRows p.mark,hostRows (fun f=>(d.src f,d.dst f)),
   hostRows (fun f=>(s.fromGap f,s.toGap f)),hostRows p.flip,hostRows p.split.inner,
   hostRows (fun v=>p.split.vertex v)⟩
theorem socketDeck_read (e:b.Cells) (n:b.Nodes) (y:p.Y) (f:p.split.Gap) (i:E) (v:V) :
    let s:=Shape.PreparedRow.standardSockets p
    let a:=p.socketDeck
    (hostQuery a.port (e,n)).1=some (s.peg e n) ∧ (hostQuery a.closed e).1=some (s.closed e) ∧
    (hostQuery a.piece e).1=some (p.install.edge e) ∧ (hostQuery a.mark y).1=some (p.mark y) ∧
    (hostQuery a.ends f).1=some ((p.split.diagram.turn p.flip).src f,(p.split.diagram.turn p.flip).dst f) ∧
    (hostQuery a.gap f).1=some (s.fromGap f,s.toGap f) ∧ (hostQuery a.flip f).1=some (p.flip f) ∧
    (hostQuery a.inner i).1=some (p.split.inner i) ∧ (hostQuery a.vertex v).1=some (p.split.vertex v) := by
  simp only [socketDeck,hostQuery_read,and_self]
theorem socketDeck_budget (hp:placementBook H b=some p) (e:b.Cells) (n:b.Nodes) (y:p.Y)
    (f:p.split.Gap) (i:E) (v:V) :
    let a:=p.socketDeck
    (hostQuery a.port (e,n)).2+(hostQuery a.closed e).2+(hostQuery a.piece e).2+
      (hostQuery a.mark y).2+(hostQuery a.ends f).2+(hostQuery a.gap f).2+
      (hostQuery a.flip f).2+(hostQuery a.inner i).2+(hostQuery a.vertex v).2 ≤
        (3*(bookSize H h)^2+1)+8*(3*bookSize H h+1) := by
  let c:=bookSize H h
  have B:=book_bounded H b hp
  unfold entries at B
  have be:Fintype.card b.Cells≤c:=by dsimp only [c];omega
  have bn:Fintype.card b.Nodes≤c:=by dsimp only [c];omega
  have byy:Fintype.card p.Y≤c:=by dsimp only [c];omega
  have bf:Fintype.card p.split.Gap≤c:=by dsimp only [c];omega
  have bi:Fintype.card E≤c:=by dsimp only [c];omega
  have bv:Fintype.card V≤c:=by dsimp only [c];omega
  let s:=Shape.PreparedRow.standardSockets p;let d:=p.split.diagram.turn p.flip
  have A:=hostQuery_cost (fun u:b.Cells×b.Nodes=>s.peg u.1 u.2) (e,n)
  have C:=hostQuery_cost s.closed e
  have P:=hostQuery_cost (fun e=>p.install.edge e) e
  have Y:=hostQuery_cost p.mark y
  have F:=hostQuery_cost (fun f=>(d.src f,d.dst f)) f
  have G:=hostQuery_cost (fun f=>(s.fromGap f,s.toGap f)) f
  have L:=hostQuery_cost p.flip f
  have I:=hostQuery_cost p.split.inner i
  have V:=hostQuery_cost (fun v=>p.split.vertex v) v
  rw [Fintype.card_prod] at A
  have M:Fintype.card b.Cells*Fintype.card b.Nodes≤c^2:=by rw [pow_two];exact Nat.mul_le_mul be bn
  dsimp only [socketDeck]
  change _≤(3*c^2+1)+8*(3*c+1)
  omega
#print axioms socketDeck_read
#print axioms socketDeck_budget
end
end KiwiLean.R412.Routing.Diagram.Search.Placement
