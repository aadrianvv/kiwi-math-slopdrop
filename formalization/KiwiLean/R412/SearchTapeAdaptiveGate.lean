import KiwiLean.R412.SearchTapeAdaptiveRun
import KiwiLean.R412.SearchTapeFoldInvariant

/-! No assumption that the first random trajectory wins: simulate the
original whole dynamic gate, including false LP, retry, hard rejection,
all separating corrections, and the absorbing accepted branch. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive Adaptive.ExactLP PrivateGrid
variable {σ τ α β:Type} {m r:ℕ}

theorem wordGate_view (P:System (Fin r) m) (ps:List (Fin r×Inequality m)) (b A:ℕ)
    (B:HoldsRows P ps) (ok:inputOK ps) (inspect:TapeRow m→σ→Option (TapeRow m)×ℕ)
    (see:Point m→τ→Option (Point m)) (decode:σ→τ) (run:TapeRow m→α→Guarded σ×ℕ)
    (test:Point m→β→Guarded τ) (coins:α→β)
    (R:∀v:TapeRow m,v.ok→∀w,mapGuard decode (run v w).1=test v.point (coins w))
    (I:∀v:TapeRow m,v.ok→∀s,(inspect v s).1.map TapeRow.point=see v.point (decode s))
    (u:Fin (outer m A)→α) :
    mapGuard (ActiveRecord.view decode) (wordGate ps b A inspect run u).1=
      unchargedGate (decision P (ps.map Prod.fst) b) (oracle P (ps.map Prod.fst) b) see A test
        (outer m A) (fun i=>coins (u i)) := by
  let v:=zrow m;let x:=oracleWords ps b v.1
  let f:=adaptiveTick ps b A inspect run;let start : ActiveRecord σ m := (x.1,none)
  have E:(binaryGate ps b).1=decision P (ps.map Prod.fst) b := by
    simpa only [binaryGate,Fintype.card_fin] using digitalDecision_read P ps B rowEq (fun i j=>(rowEq_spec i j).1) b
  have H:=oracleWords_read P ps v.1 b B ok zrow_ok
  have z:start.view decode=(oracle P (ps.map Prod.fst) b 0,none) := by
    change (x.1.point,none)=_;rw [H.2,zrow_read]
  have F (q:ActiveRecord σ m) (xo:q.1.ok) (j w):=
    adaptiveTick_view P ps b A B ok inspect see decode run test coins q xo j w (R q.1 xo w) (I q.1 xo)
  have keep (j) (a:Fin j→α) (q:ActiveRecord σ m) (Q:(forwardCells f start j a).1=some (some q)) : q.1.ok :=
    forwardCells_invariant f start (fun _ q=>q.1.ok) H.1 (fun k p good w=>(F p good k w).2) j a q Q
  have V:=forwardCells_view f start (observedStep (oracle P (ps.map Prod.fst) b) see A test)
    (ActiveRecord.view decode) coins (outer m A) u
    (fun j _ a p live w=>(F p (keep j a p live) j w).1)
  rw [z] at V
  have zeroFun:(0:Point m)=(fun _:Fin m=>0):=by funext i;rfl
  rw [zeroFun] at V
  dsimp only [f,start,x,v] at V
  by_cases yes:(binaryGate ps b).1=true
  · simpa only [wordGate,unchargedGate,←E,ite_eq_left yes] using V
  simp [wordGate,unchargedGate,←E,yes,mapGuard]

#print axioms forwardCells_invariant
#print axioms wordGate_view
end KiwiLean.R412.BitWork
