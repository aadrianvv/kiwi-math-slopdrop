import KiwiLean.R412.SearchTapeRestoreBudget
import KiwiLean.R412.SearchTapeFoldInvariant
import KiwiLean.R412.SearchTapeFiniteGate

/-! The adaptive controller is budgeted on every executed prefix. A
failed feasibility gate does not call the optimizer. At a successful
gate the true input supplies the ledger: no assumed optimizer, chosen
starting point, or supplied bounds on adaptively generated fractions. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 200000
namespace KiwiLean.R412.BitWork
open Adaptive Adaptive.ExactLP PrivateGrid
variable {σ α:Type} {m r b A C:ℕ}

def roundTickBill (m r p b A K kr ki:ℕ):=kr+ki+restoreBill m r p b A K+12
def gateFee (m r p b A K kr ki:ℕ):=digitalBill m p r b (2*(r+m+1)+5)+
  (1+m*(1+3)+(m+1)*(m+2)+3)+oracleBill m r p b 1 K+
  (2+outer m A*(roundTickBill m r p b A K kr ki+4))+7

theorem adaptiveTick_fee (P:System (Fin r) m) (ps:List (Fin r×Inequality m))
    (ok:inputOK ps) (base:HoldsRows P ps) (all:∀i,i∈ps.map Prod.fst)
    (box:P.box) (hb:P.bits b) (K:ℕ) (power:∀m r p a s,minBill m r p a s≤(m+r+p+a+s+2)^K)
    (H:Ledger P.feasible (oracle P (ps.map Prod.fst) b) (countedOracle P (ps.map Prod.fst) b) r b A C)
    (inspect:TapeRow m→σ→Option (TapeRow m)×ℕ) (run:TapeRow m→α→Guarded σ×ℕ)
    (q:ActiveRecord σ m) (a:α) (j:ℕ) (hj:j<outer m A) (xo:q.1.ok)
    (X:Position P.feasible r b A (j*inner m A) q.1.point)
    (kr ki:ℕ) (R:(run q.1 a).2≤kr)
    (I:∀s,(run q.1 a).1=some (some s)→(inspect q.1 s).2≤ki ∧
       ∀z∈(inspect q.1 s).1,z.ok ∧ Coeffs z A) :
    (adaptiveTick ps b A inspect run q j a).2≤roundTickBill m r ps.length b A K kr ki ∧
     ∀v,(adaptiveTick ps b A inspect run q j a).1=some (some v)→
        v.1.ok ∧ Position P.feasible r b A ((j+1)*inner m A) v.1.point := by
  let L:=inner m A;let sb:=restoreBill m r ps.length b A K
  have limit:j*L+L≤total m A:=by rw [←Nat.succ_mul];exact Nat.mul_le_mul_right _ hj
  have raised:=X.raise H (Nat.mul_le_mul_right L (Nat.le_succ j))
  rcases q with ⟨x,hit⟩;cases hit with
  | some hit=>
    refine ⟨(by dsimp only [adaptiveTick,roundTickBill];omega),?_⟩
    intro v e;cases Option.some.inj (Option.some.inj e);exact ⟨xo,raised⟩
  | none=>
    change (run x a).2≤kr at R
    change x.ok at xo
    cases t:(run x a).1 with
    | none=>simp only [adaptiveTick,t,reduceCtorEq,false_implies,implies_true,and_true]
            dsimp only [roundTickBill];omega
    | some val=>cases val with
      | none=>
        simp only [adaptiveTick,t]
        refine ⟨?_,?_⟩
        · change (run x a).2+3≤kr+ki+sb+12;omega
        intro v e;cases Option.some.inj e
      | some s=>
        have Is:=I s t
        let z:=inspect x s
        have CC:z.2≤ki:=Is.1
        cases g:z.1 with
        | none=>
          change (inspect x s).1=none at g
          simp only [adaptiveTick,t,probeAdvance,g]
          refine ⟨(by change (run x a).2+(z.2+4)+4≤_;unfold roundTickBill;omega),?_⟩
          intro v e;cases Option.some.inj (Option.some.inj e);exact ⟨xo,raised⟩
        | some w=>
          change (inspect x s).1=some w at g
          obtain ⟨wo,ws⟩:=Is.2 w (Option.mem_def.mpr g)
          have C:=restoreCut_fee P ps ok base all box hb K power H x w xo wo ws X limit
          have F:=restoreCut_read P ps b A base ok x w xo
          let u:=restoreCut ps b A x w
          have cost:u.2≤sb:=C.1
          simp only [adaptiveTick,t,probeAdvance,g]
          refine ⟨(by change (run x a).2+(z.2+u.2+4)+4≤_;change _≤kr+ki+sb+12;omega),?_⟩
          intro v live
          obtain ⟨y,e,hy⟩:=Option.map_eq_some_iff.mp (Option.some.inj live)
          cases hy
          have mem:y∈u.1:=Option.mem_def.mpr e
          exact ⟨F.2 y mem,(Nat.succ_mul _ _) ▸ C.2 y mem⟩

theorem wordGate_end (P:System (Fin r) m) (ps:List (Fin r×Inequality m))
    (ok:inputOK ps) (base:HoldsRows P ps) (all:∀i,i∈ps.map Prod.fst)
    (box:P.box) (hb:P.bits b) (hm:0<m) (ha:0<A)
    (K:ℕ) (power:∀m r p a s,minBill m r p a s≤(m+r+p+a+s+2)^K)
    (inspect:TapeRow m→σ→Option (TapeRow m)×ℕ) (run:TapeRow m→α→Guarded σ×ℕ)
    (kr ki:ℕ) (R:∀x:TapeRow m,x.ok→P.feasible x.point→Coeffs x (solutionBits m r b A+1)→∀a,
      (run x a).2≤kr ∧ ∀s,(run x a).1=some (some s)→
        (inspect x s).2≤ki ∧ ∀z∈(inspect x s).1,z.ok ∧ Coeffs z A)
    (u:Fin (outer m A)→α) :
    (wordGate ps b A inspect run u).2≤gateFee m r ps.length b A K kr ki ∧
    ∀q,(wordGate ps b A inspect run u).1=some (some q)→
      q.1.ok ∧ P.feasible q.1.point ∧ Coeffs q.1 (solutionBits m r b A+1) := by
  let gate:=binaryGate ps b
  have dec:=finiteGate_correct P ps base ok all b hb box
  have D:gate.2≤digitalBill m ps.length r b (2*(r+m+1)+5):=dec.2
  by_cases pass:gate.1=true
  · obtain ⟨w,fw⟩:=dec.1.mp pass
    obtain ⟨lo,_,enc⟩:=oracle_spec all box hb fw
    let C:=rowTests m r (ps.map Prod.fst).length b (width m r b A)
    have H:Ledger P.feasible (oracle P (ps.map Prod.fst) b) (countedOracle P (ps.map Prod.fst) b) r b A C :=
      ⟨hm,ha,lo,by simpa only [Fintype.card_fin] using enc,
        fun c hc=>by simpa only [Fintype.card_fin] using countedOracle_spec all P b hc⟩
    let z:=zrow m;let x:=oracleWords ps b z.1;let start:ActiveRecord σ m:=(x.1,none)
    have Z:=oracleWords_read P ps z.1 b base ok zrow_ok
    have X:start.1.point=oracle P (ps.map Prod.fst) b 0:=by change x.1.point=_;rw [Z.2,zrow_read]
    have init:Position P.feasible r b A 0 start.1.point:=by
      rw [X]; exact ⟨lo.feasible _,by simpa only [iterBound,pow_zero,mul_one] using H.encoding (0:Point m)⟩
    let f:=adaptiveTick ps b A inspect run;let W:=roundTickBill m r ps.length b A K kr ki
    let Inv:ℕ→ActiveRecord σ m→Prop:=fun j q=>j≤outer m A→q.1.ok ∧ Position P.feasible r b A (j*inner m A) q.1.point
    have next (j) (q:ActiveRecord σ m) (a:α) (hj:j<outer m A) (good:Inv j q) :
        (f q j a).2≤W ∧ ∀p,(f q j a).1=some (some p)→
        p.1.ok ∧ Position P.feasible r b A ((j+1)*inner m A) p.1.point := by
      obtain ⟨qo,pos⟩:=good hj.le
      have small:=pos.bits H (Nat.mul_le_mul_right _ hj.le)
      have V:=R q.1 qo pos.feasible small a
      exact adaptiveTick_fee P ps ok base all box hb K power H inspect run q a j hj qo pos kr ki V.1 V.2
    have recog (j) (v:Fin j→α) (p:ActiveRecord σ m) (e:(forwardCells f start j v).1=some (some p)) :
        Inv j p := by
      apply forwardCells_invariant f start Inv (fun _=>⟨Z.1,by simpa only [Nat.zero_mul] using init⟩) _ j v p e
      intro i q good a p success hi;exact (next i q a hi good).2 p success
    have tick:=forwardCells_work f start _ W u (fun j hj v p live a=>(next j p a hj (recog j v p live)).1)
    have zero:Coeffs z.1 1:=by intro i;rw [show z.1.point=0 from zrow_read];exact Short.zero
    have cx:=oracleWords_work P ps z.1 b 1 K base ok zrow_ok all box hb ⟨w,fw⟩ zero power
    have cz:z.2≤1+m*(1+3)+(m+1)*(m+2)+3:=tabulate_work (fun _=>(zeroTape,1)) 1 (fun _=>le_rfl)
    refine ⟨?_,?_⟩
    · change (if gate.1 then _ else _:Guarded (ActiveRecord σ m)×ℕ).2≤_
      rw [ite_eq_left pass]
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add D cz) cx) tick) 7
    intro q hq
    have live:(forwardCells f start (outer m A) u).1=some (some q):=by
      change (if gate.1 then _ else _:Guarded (ActiveRecord σ m)×ℕ).1=_ at hq
      simpa only [ite_eq_left pass] using hq
    obtain ⟨qo,pos⟩:=recog (outer m A) u q live le_rfl
    exact ⟨qo,pos.feasible,pos.bits H le_rfl⟩
  refine ⟨?_,?_⟩
  · change (if gate.1 then _ else _:Guarded (ActiveRecord σ m)×ℕ).2≤_
    rw [ite_eq_right pass];change gate.2+3≤_;unfold gateFee;omega
  intro q hq
  change (if gate.1 then _ else _:Guarded (ActiveRecord σ m)×ℕ).1=_ at hq
  rw [ite_eq_right pass] at hq;cases Option.some.inj hq

theorem wordGate_fee (P:System (Fin r) m) (ps:List (Fin r×Inequality m))
    (ok:inputOK ps) (base:HoldsRows P ps) (all:∀i,i∈ps.map Prod.fst)
    (box:P.box) (hb:P.bits b) (hm:0<m) (ha:0<A)
    (K:ℕ) (power:∀m r p a s,minBill m r p a s≤(m+r+p+a+s+2)^K)
    (inspect:TapeRow m→σ→Option (TapeRow m)×ℕ) (run:TapeRow m→α→Guarded σ×ℕ)
    (kr ki:ℕ) (R:∀x:TapeRow m,x.ok→P.feasible x.point→Coeffs x (solutionBits m r b A+1)→∀a,
      (run x a).2≤kr ∧ ∀s,(run x a).1=some (some s)→
        (inspect x s).2≤ki ∧ ∀z∈(inspect x s).1,z.ok ∧ Coeffs z A)
    (u:Fin (outer m A)→α) :
    (wordGate ps b A inspect run u).2≤gateFee m r ps.length b A K kr ki :=
  (wordGate_end P ps ok base all box hb hm ha K power inspect run kr ki R u).1

#print axioms adaptiveTick_fee
#print axioms wordGate_end
#print axioms wordGate_fee
end KiwiLean.R412.BitWork
