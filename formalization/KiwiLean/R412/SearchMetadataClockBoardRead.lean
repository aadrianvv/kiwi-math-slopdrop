import KiwiLean.R412.SearchMetadataBoardHotFees
import KiwiLean.R412.SearchTapeFaceInterface
/-! Correctness of the live board consumers on every parsed LP point.
The auxiliary finite maxima in Prop are only used to infer validity;
time bounds use the independent explicit query circuits. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 450000
namespace KiwiLean.R412.Routing.Diagram.Search.BoardMeter
open BitWork Bump.Exact Adaptive
variable {A X I L E:Type} {N m:ℕ} {n:E→ℕ}
private theorem uniform_finite [Fintype A] (f:A→QRead):
    ∃w c:ℕ,∀a,(f a).1.width≤w ∧ (f a).2≤c := by
  classical
  refine ⟨∑a,(f a).1.width,∑a,(f a).2,fun a=>⟨?_,?_⟩⟩
  · exact Finset.single_le_sum (f:=fun a=>(f a).1.width) (fun _ _=>Nat.zero_le _) (Finset.mem_univ _)
  · exact Finset.single_le_sum (f:=fun a=>(f a).2) (fun _ _=>Nat.zero_le _) (Finset.mem_univ _)
theorem liveBoard_reads [Fintype X] [DecidableEq X] [Fintype E]
    (T:Tables X I L E N m n) (get:X→X→Records X L E×ℕ) (rows:List X) (all:∀u,u∈rows)
    (G:Models T.board get) (s k:ℕ) (F:Fits get s k) (p:FacePage X I E N m n)
    (rankCash:E→ℕ×ℕ) (M:ℕ) (y:TapeRow m) (ok:y.ok) (H:p.Reads T y) (j:ℕ) (x z:X):
    GoodRead (atLevel N j (fun i=>profileRead get (p.paidMetric rankCash M y i) p.bound x z) zeroTape) (T.profile M y.point j x z) ∧
    ((atLevel N j (fun i=>blockRead get rows (p.rawDistance y i) (lambdaWord M p.bound) x) false).1=true↔x∈T.blocked M y.point j) := by
  let d:=p.paidMetric rankCash M y;let t:=p.rawDistance y
  let A:=Fin (N+1)×E×X×X
  rcases uniform_finite (fun a:A=>d a.1 a.2.1 a.2.2.1 a.2.2.2) with ⟨w,c,C⟩
  rcases uniform_finite (fun a:A=>t a.1 a.2.1 a.2.2.1 a.2.2.2) with ⟨v,q,V⟩
  let W:=w+p.bound.1.width;let U:=c+p.bound.2
  have B:p.bound.1.width≤W:=Nat.le_add_left ..;have K:p.bound.2≤U:=Nat.le_add_left ..
  have P (i:Fin (N+1)) (e:E) (x z:X):=p.query_reads T rankCash M y ok H i e false x z
  have D (i:Fin (N+1)) (e:E) (x z:X):(d i e x z).1.valid ∧ (d i e x z).1.width≤W ∧ (d i e x z).2≤U:=
    ⟨(P i e x z).2.2.1,(C (i,e,x,z)).1.trans (Nat.le_add_right ..),(C (i,e,x,z)).2.trans (Nat.le_add_right ..)⟩
  have Z (i:Fin (N+1)) (e:E) (x z:X):(t i e x z).1.valid ∧ (t i e x z).1.width≤v ∧ (t i e x z).2≤q:=
    ⟨(P i e x z).1.1,V (i,e,x,z)⟩
  have Q:=lambdaWord_read T M p.bound H.bound
  exact ⟨⟨(profileHot_fee get d p.bound s k W U F x z j D B K).1,
    tableProfile_spec T get G y.point p.bound H.bound.2 d (fun i e x z=>(P i e x z).2.2.2) W U D B K j x z⟩,
    tableBlocked_spec T get G rows all y.point _ Q.1 Q.2 t (fun i e x z=>(P i e x z).1.2) v q Z j x⟩
#print axioms liveBoard_reads
end KiwiLean.R412.Routing.Diagram.Search.BoardMeter
