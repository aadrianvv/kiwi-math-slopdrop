import KiwiLean.R412.SearchTapeStripProject
import KiwiLean.R412.SearchTapeFaceFees
import KiwiLean.R412.SearchTapeQueryBudget

/-! Concrete board-facing primitives. Both signed strip computations
pay the numerical degree lookup driving the chosen-site loop, even
though casts of finite alphabet indices themselves carry no data. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 230000
namespace KiwiLean.R412.BitWork
open Bump.Exact Adaptive
variable {X I E L:Type} {N m:ℕ} {n:E→ℕ}

def FacePage.rawDistance (p:FacePage X I E N m n) (y:TapeRow m) (j:Fin (N+1)) (e:E) (x z:X):QRead:=
  (p.face j e).probe y (.inl (x,z))
def FacePage.paidPart (p:FacePage X I E N m n) (rankCash:E→ℕ×ℕ) (M:ℕ) (y:TapeRow m) (j:Fin (N+1)) (e:E) (u:Bool) (x:X):QRead:=
  let r:=rankCash e;let a:=p.part M y j e u x;(a.1,a.2+3*r.2+5)
def FacePage.paidMetric (p:FacePage X I E N m n) (rankCash:E→ℕ×ℕ) (M:ℕ) (y:TapeRow m) (j:Fin (N+1)) (e:E) (x z:X):QRead:=
  let r:=rankCash e;let a:=p.normalized M y j e x z;(a.1,a.2+6*r.2+7)

theorem FacePage.query_reads [DecidableEq X] (p:FacePage X I E N m n) (T:Tables X I L E N m n)
    (rankCash:E→ℕ×ℕ) (M:ℕ) (y:TapeRow m) (ok:y.ok) (H:p.Reads T y)
    (j:Fin (N+1)) (e:E) (u:Bool) (x z:X):
    GoodRead (p.rawDistance y j e x z) ((T.strip y.point j e).d x z) ∧
    GoodRead (p.paidPart rankCash M y j e u x) (T.part M y.point e j u x) ∧
    GoodRead (p.paidMetric rankCash M y j e x z) (T.normalized M y.point j e x z):=
  ⟨⟨(ok _).1,(H.face j e).distance ..⟩,(p.netValues T M y ok H j e u x z).2,p.normalized_read T M y ok H j e x z⟩

def lamCap (M:ℕ) (b:QueryCap) :=
  ((QueryCap.literal 1).serial ((QueryCap.literal 100).serial (QueryCap.nat M))).serial ((QueryCap.literal 100000).serial b)
def gapCap (M:ℕ) (b:QueryCap) :=
  ((QueryCap.literal 1000).serial (lamCap M b)).join ((lamCap M b).serial ((QueryCap.literal 10).serial b))

theorem lambda_fits (M:ℕ) {b:QRead} {p:QueryCap} (H:p.Holds b):(lamCap M p).Holds (lambdaWord M b):=
  QueryCap.op (QueryCap.op (QueryCap.lit_read 1) (QueryCap.op (QueryCap.lit_read 100) (QueryCap.nat_read M) .times) .divide)
    (QueryCap.op (QueryCap.lit_read 100000) H .times) .divide
theorem gap_fits (M:ℕ) {b:QRead} {p:QueryCap} (H:p.Holds b) (u:Bool):(gapCap M p).Holds (stepWord M b u):=by
  let a:=(QueryCap.literal 1000).serial (lamCap M p)
  let c:=(lamCap M p).serial ((QueryCap.literal 10).serial p)
  cases u with
  | false=>
    have h:c.Holds (stepWord M b false):=QueryCap.op (lambda_fits M H) (QueryCap.op (QueryCap.lit_read 10) H .times) .divide
    exact ⟨h.1,h.2.1.trans (Nat.le_add_left ..),h.2.2.trans (Nat.le_add_left ..)⟩
  | true=>
    have h:a.Holds (stepWord M b true):=QueryCap.op (QueryCap.lit_read 1000) (lambda_fits M H) .times
    exact ⟨h.1,h.2.1.trans (Nat.le_add_right ..),h.2.2.trans (Nat.le_add_right ..)⟩

structure FacePage.RawCaps (p:FacePage X I E N m n) (y:TapeRow m) (w k:ℕ):Prop where
  pos : 1≤w
  col : ∀j e u,((p.face j e).col u).2≤k
  site : ∀j e i,((p.face j e).site i).2≤k
  root : ∀j e,(p.face j e).root.2≤k
  norm : ∀j e,(p.face j e).norm.1.width≤w ∧ (p.face j e).norm.2≤k
  weights : ∀e i,i∈p.labels e→(p.weights i).1.width≤w ∧ (p.weights i).2≤k
  marked : ∀e i,i∈p.labels e→∀x,(p.marked e i x).2≤k
  scale : ∀j,(p.scale j).1.width≤w ∧ (p.scale j).2≤k
  bound : p.bound.1.width≤w ∧ p.bound.2≤k
  base : p.base.1.width≤w ∧ p.base.2≤k
  vector : ∀i,(y.fetch i).1.width≤w

def partCap (deg names xs m M w k:ℕ) :QueryCap:=
  let step:=gapCap M ⟨w,k⟩;let W:=w+step.width;let K:=k+step.fee
  ⟨faceWidth deg names W,faceFee deg names xs m W K+step.fee+k+k+5⟩

theorem FacePage.at_fees [DecidableEq X] (p:FacePage X I E N m n) (T:Tables X I L E N m n) (M:ℕ)
    (y:TapeRow m) (ok:y.ok) (H:p.Reads T y) (w k:ℕ) (C:p.RawCaps y w k)
    (j:Fin (N+1)) (e:E) (u:Bool) (x z:X):
    let a:=partCap (n e) (p.labels e).length p.source.length m M w k
    a.Holds (p.atSpacing M y j e u x z) ∧ a.Holds (p.part M y j e u x):=by
  intro a
  let cap:=gapCap M ⟨w,k⟩;let W:=w+cap.width;let K:=k+cap.fee;let ep:=stepWord M p.bound u
  have b:(⟨w,k⟩:QueryCap).Holds p.bound:=⟨H.bound.1,C.bound⟩
  have B:cap.Holds ep:=gap_fits M b u
  have wW:w≤W:=Nat.le_add_right ..;have kK:k≤K:=Nat.le_add_right ..
  have V:=(p.face j e).numerics_fee y ok W K (T.strip y.point j e) (H.face j e) (T.labels.onEdge (T.support e))
    p.weights (p.marked e) p.source (p.labels e) (p.scale j).1 ep.1 p.base.1 (H.nodup e) (H.labels e) H.source
    (C.pos.trans wW) ((C.scale j).1.trans wW) ⟨B.1,B.2.1.trans (Nat.le_add_left ..)⟩
    ⟨H.base.1,C.base.1.trans wW⟩ (fun u=>(C.col j e u).trans kK) (fun i=>(C.site j e i).trans kK)
    ((C.root j e).trans kK) ⟨(C.norm j e).1.trans wW,(C.norm j e).2.trans kK⟩ (fun i=>(C.vector i).trans wW)
    (fun i hi=>⟨(H.weights e i hi).1,(H.weights e i hi).2,(C.weights e i hi).1.trans wW,(C.weights e i hi).2.trans kK⟩)
    (fun i hi x=>⟨H.member e i hi x,(C.marked e i hi x).trans kK⟩) x z
  have U:=p.netValues T M y ok H j e u x z
  have bump (c a:ℕ) (h:c≤a):c+ep.2+(p.scale j).2+p.base.2+5≤a+cap.fee+k+k+5:=
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h B.2.2) (C.scale j).2) C.base.2) 5
  exact ⟨⟨U.1.1,V.1.1,bump _ _ V.1.2⟩,U.2.1,V.2.1,bump _ _ V.2.2⟩

theorem FacePage.query_fees [DecidableEq X] (p:FacePage X I E N m n) (T:Tables X I L E N m n)
    (rankCash:E→ℕ×ℕ) (M:ℕ) (y:TapeRow m) (ok:y.ok) (H:p.Reads T y)
    (w k:ℕ) (C:p.RawCaps y w k) (j:Fin (N+1)) (e:E) (u:Bool) (x z:X):
    let a:=partCap (n e) (p.labels e).length p.source.length m M w k
    let norm:=a.serial a
    (⟨w,faceProbeFee m k⟩:QueryCap).Holds (p.rawDistance y j e x z) ∧
    (⟨a.width,a.fee+3*(rankCash e).2+5⟩:QueryCap).Holds (p.paidPart rankCash M y j e u x) ∧
    (⟨norm.width,norm.fee+6*(rankCash e).2+7⟩:QueryCap).Holds (p.paidMetric rankCash M y j e x z):=by
  intro a norm
  have U:=p.at_fees T M y ok H w k C j e u x z
  have V:norm.Holds (p.normalized M y j e x z):=QueryCap.op (p.at_fees T M y ok H w k C j e false x z).1
    (p.at_fees T M y ok H w k C j e true x z).1 .max
  exact ⟨⟨(ok _).1,C.vector _,Nat.add_le_add_right (Nat.add_le_add (C.col j e (.inl (x,z))) (fetch_work ..)) 3⟩,
    ⟨U.2.1,U.2.2.1,Nat.add_le_add_right (Nat.add_le_add_right U.2.2.2 _) _⟩,
    V.1,V.2.1,Nat.add_le_add_right (Nat.add_le_add_right V.2.2 _) _⟩

#print axioms FacePage.query_reads
#print axioms FacePage.query_fees
end KiwiLean.R412.BitWork
