import KiwiLean.R412.SearchMetadataAccessorCore
import KiwiLean.R412.SearchMetadataClockSeeds
import KiwiLean.R412.SearchMetadataFlags
import KiwiLean.R412.SearchRawDeck
/-! Eager non-LP Menu bits, including the true aux marker set and
forbidden sets on bad rows. Repeated chart queries cannot call a graph,
run a shortest path or re-evaluate a radial test. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 420000
namespace KiwiLean.R412.Routing.Diagram.Search.Shape
open Adaptive StaticMeter ForestMeter
variable {h:ℕ} (b:Shape h) {X:Type} [DecidableEq X]
structure GuardDesk (E X:Type) where
  allowed:List ((E×X)×Bool)
  frozen:List ((E×X)×Bool)
  aux:List X
def guardDesk (edges:List b.Cells) (xs:List (b.Points (X:=X))) (r:b.Cells→b.Points (X:=X)→Half×ℕ)
    (t:b.Points (X:=X)→b.Palette×ℕ) (rays:List b.RawRays) (d k:ℕ) :=
  let a:=pairFlagCells edges xs (fun e x=>b.supportRead t e x k) k
  let f:=pairFlagCells edges xs (b.frozenRead r t rays d k) k
  let v:=flagList (fun x:b.Points (X:=X)=>(x.isRight,2)) k xs
  ((⟨a.1,f.1,v.1⟩:GuardDesk b.Cells (b.Points (X:=X))),a.2+f.2+v.2+5)
def pairFlagFee (n m q k:ℕ):=ForestMeter.crossCost n m*(k+1)+(1+n*m*(q+k+3+4))+4
def guardBill (n m r d k w c u:ℕ):=let f:=u+(u+2*k+5)+(r*((farBill d w c+2*k+5)+3)+2)+6
  pairFlagFee n m (u+2*k+5) k + pairFlagFee n m f k +(1+m*(2+k+4))+5
omit [DecidableEq X] in
theorem guardDesk_fee (edges:List b.Cells) (xs:List (b.Points (X:=X))) (r:b.Cells→b.Points (X:=X)→Half×ℕ)
    (t:b.Points (X:=X)→b.Palette×ℕ) (rays:List b.RawRays) (d k w c u:ℕ)
    (W:∀e z,(r e z).1.cap≤w) (C:∀e z,(r e z).2≤c) (U:∀z,(t z).2≤u):
    (b.guardDesk edges xs r t rays d k).2≤guardBill edges.length xs.length rays.length d k w c u := by
  have P (e:b.Cells) (x:b.Points (X:=X)) : (b.supportRead t e x k).2≤u+2*k+5 :=
    Nat.add_le_add_right (Nat.add_le_add_right (U x) _) 5
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (pairFlag_fee edges xs _ k _ P)
    (pairFlag_fee edges xs _ k _ (b.frozenRead_work r t rays d k w c u · · W C U)))
    (flagList_work (fun x:b.Points (X:=X)=>(x.isRight,2)) k 2 (fun _=>le_rfl) xs)) 5
namespace PreparedRow
open Markers Stretch.Cone.Run Spread
variable {b} {V E:Type} [Fintype X] {H:Diagram V E} {D:ℕ} {g:Adj X} {xs:List X} {c:b.Clues X}
    (w:b.PreparedRow g xs c D)
theorem guardDesk_actual (edges:List b.Cells) (he:∀e,e∈edges) (p:Placement H b) (scr:b.Script) [Nonempty b.Cells]
    (o:X) (hx:∀z,z∈xs) (r:b.Cells→b.Points (X:=X)→Half×ℕ)
    (t:b.Points (X:=X)→b.Palette×ℕ) (rays:List b.RawRays) (hr:∀v,v∈rays) (k:ℕ)
    (T:∀z,(t z).1=w.tag z) (R:∀e z,(r e z).1.read=w.feed e z) (e:b.Cells) (x:b.Points (X:=X)):
    let C:=w.toCode p scr o hx
    let d:=20000*stepD (b:=b) (D:=D)
    let guards:=(b.guardDesk edges (b.points xs) r t rays d k).1
    ((flagRead guards.allowed k (e,x)).1=true↔x∈C.scales.support e) ∧
    ((flagRead guards.frozen k (e,x)).1=true↔x∈C.chart.forbidden e) ∧
    guards.aux.toFinset=C.aux := by
  let all:=b.points_complete hx
  let s:=fun a z=>b.supportRead t a z k
  let f:=b.frozenRead r t rays (20000*stepD (b:=b) (D:=D)) k
  constructor
  · exact (congrArg (·=true) (pairFlag_read edges (b.points xs) s k k e x (he e) (all x))).to_iff.trans
      ((b.supportRead_true t e x k).trans (by rw [funext T];rfl))
  constructor
  · exact (congrArg (·=true) (pairFlag_read edges (b.points xs) f k k e x (he e) (all x))).to_iff.trans
      (w.frozenRead_actual r t R T rays hr hx k e x)
  · change (flagList _ _ _).1.toFinset=_
    rw [flagList_val]
    have eq: (fun z:b.Points (X:=X)=>z.isRight)=extra:=by funext z;cases z <;>rfl
    rw [eq];rfl
#print axioms guardDesk_actual
end PreparedRow
end KiwiLean.R412.Routing.Diagram.Search.Shape
