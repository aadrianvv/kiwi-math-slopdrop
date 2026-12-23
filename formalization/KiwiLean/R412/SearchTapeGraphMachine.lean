import KiwiLean.R412.SearchTapeGraphRounds
import KiwiLean.R412.SearchForestSerialTape

/-! The value retained between laps contains the actual immutable graph
bits and compiled catalogue; it is not reconstructed from the history
or rerun by the restart transition. Initial slot-state allocation and
enumeration are paid once. A returned archive is already a stored finite
set of binary words, not a row-dependent mathematical function. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
/-- Count the heterogeneous page spine itself. No page payload is decoded. -/
def deckCount {α:Type*} : List α→ℕ×ℕ
  | []=>(0,1)
  | _::q=>let z:=deckCount q;(z.1+1,z.2+3)
theorem deckCount_spec {α:Type*} (q:List α) :
    (deckCount q).1=q.length ∧ (deckCount q).2=3*q.length+1:=by
  induction q with
  | nil=>simp [deckCount]
  | cons x q ih=>
    change (deckCount q).1+1=q.length+1 ∧ (deckCount q).2+3=3*(q.length+1)+1
    rw [ih.1,ih.2];exact ⟨rfl,by omega⟩

private def allotRefs (n:ℕ):WireState (Fin n) DiskFrame×ℕ:=
  let l:=physicalRange n
  (l.1.map (fun i=>(i,none)),l.2+l.1.length*(n+3)+5)
private theorem allotRefs_val {a b:ℕ} (e:a=b):
    (cast (congrArg (fun n=>WireState (Fin n) DiskFrame) e) (allotRefs a).1)=
      (List.finRange b).map (fun i=>(i,none)):=by
  subst b
  exact congrArg (List.map (fun i:Fin a=>(i,(none:Guarded (WireOffer DiskFrame))))) (physicalRange_val a)
private theorem allotRefs_cost (n:ℕ):
    (allotRefs n).2≤8*(n+1)^2+n*(n+3)+5:=by
  simp only [allotRefs,physicalRange_val,List.length_finRange]
  exact Nat.add_le_add_right (Nat.add_le_add_right (physicalRange_cost n) _) 5

def initialRefs (ps:List (ActualPage H h n)):WireState (Fin ps.length) DiskFrame×ℕ:=
  let z:=deckCount ps;let l:=allotRefs z.1
  (cast (congrArg (fun m=>WireState (Fin m) DiskFrame) (deckCount_spec ps).1) l.1,z.2*(z.1+2)+l.2)
omit [Fintype V] [Fintype E] in
theorem initialRefs_spec (ps:List (ActualPage H h n)):
    (initialRefs ps).1=(List.finRange ps.length).map (fun i=>(i,none)) ∧
    (initialRefs ps).2≤(3*ps.length+1)*(ps.length+2)+8*(ps.length+1)^2+ps.length*(ps.length+3)+5:=by
  refine ⟨allotRefs_val (deckCount_spec ps).1,?_⟩
  change (deckCount ps).2*((deckCount ps).1+2)+(allotRefs (deckCount ps).1).2≤_
  rw [(deckCount_spec ps).1,(deckCount_spec ps).2]
  have C:=allotRefs_cost ps.length
  omega

structure TapeMachine (H:Diagram V E) (h n:ℕ) where
  input:Word
  pages:List (ActualPage H h n)
  state:WireState (Fin pages.length) DiskFrame
def machineOpen (H:Diagram V E) (h n:ℕ) (bits:List Bool) (L:SourceLaws n bits) (len:bits.length=n^2)
    (hn:2≤n) (con:(sourceGraph n bits L).Connected):TapeMachine H h n×ℕ:=
  let p:=bareCode H h n bits L len hn con
  let init:=initialRefs p.1
  (⟨bits,p.1,init.1⟩,p.2+init.2+5)
def TapeMachine.step (g:TapeMachine H h n) (coins:Word):TapeMachine H h n×Guarded (DiskFrame×Fraction)×ℕ:=
  let z:=lap (deckWidth g.pages) (deckRun g.pages (physicalSubmit g.input)) g.state coins
  (⟨g.input,g.pages,z.1⟩,z.2.1,z.2.2+4)
theorem TapeMachine.retains (g:TapeMachine H h n) (coins:Word):
    (g.step coins).1.pages=g.pages ∧ (g.step coins).1.input=g.input:=⟨rfl,rfl⟩
#print axioms initialRefs_spec
#print axioms TapeMachine.retains
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
