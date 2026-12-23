import KiwiLean.R412.SearchTerminalIndexCost

/-! The complete measured lane bill, in the actual occupied row count
and a uniform bound on the rational position input. No step depends on
an integer coordinate magnitude or number of unoccupied keys. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing
variable {n : ℕ}

def laneBill (n P Q W K D : ℕ) :=
  let I:=indexWidth W
  let J:=indexBill W K
  let K' := J+25*(I+4)+(I+2)+4
  let W' := I+4
  (1+P*(K+3))+(1+Q*(J+2))+(1+Q*(20*I+4))+25*(I+3)+
  (1+Q*(K'+2))+(1+Q*(2+Q*(40*W'+6)))+
  (1+Q*binStepBill n Q W' K' D)+4

theorem terminalLane_work (rows : List (Fin n)) (onEdge : Fin n→Bool×ℕ)
    (pos : Fin n→Fraction×ℕ) (U : Fraction×ℕ) (left right : Fin n) (closed : Bool)
    (d : Fin n→Fin n→ℕ×ℕ) (W K D : ℕ)
    (hW : 6≤W) (hp : ∀ x,(pos x).1.width≤W) (hU : U.1.width≤W)
    (cp : ∀ x,(pos x).2≤K) (cU : U.2≤K) (ce : ∀ x,(onEdge x).2≤K)
    (cd : ∀ x y,(d x y).2≤D) :
    let Q:=(filterRows onEdge rows).1.length
    Q≤rows.length ∧ (terminalLane rows onEdge pos U left right closed d).1.length≤Q*Q ∧
      (terminalLane rows onEdge pos U left right closed d).2≤laneBill n rows.length Q W K D := by
  let r:=filterRows onEdge rows
  let Q:=r.1.length
  let I:=indexWidth W
  let J:=indexBill W K
  let ix:=fun x=>terminalIndex (pos x) U
  have H (x : Fin n): (ix x).1.length≤I ∧ (ix x).2≤J:=terminalIndex_work (pos x) U W K hW (hp x) hU (cp x) cU
  have R:=filterRows_work onEdge rows K ce
  let v:=collectKeys ix r.1
  have V:=collectKeys_work ix r.1 I J (fun x=>(H x).1) (fun x=>(H x).2)
  let p:=maxKey v.1
  have P:=maxKey_work v.1 I V.2.1
  let top:=plus p.1 [false,true]
  have C:=plus_size p.1 [false,true]
  have T : top.1.length≤I+2 := by
    change (plus p.1 [false,true]).1.length≤_
    rw [C.1]
    have PL : p.1.length≤I:=P.1
    have H' : 2≤I:=by unfold I indexWidth;omega
    change max p.1.length 2+1≤I+2
    have H'' : max p.1.length 2≤I:=max_le PL H'
    omega
  have TC : top.2≤25*(I+3):=C.2.trans (Nat.mul_le_mul_left _ (by have H : p.1.length≤I:=P.1; change p.1.length+2+1≤I+3;omega))
  let key:=keyWord top.1 ix left right closed
  let W':=I+4
  let K':=J+25*(I+4)+(I+2)+4
  have KX (x : Fin n): (key x).1.length≤W' ∧ (key x).2≤K' :=
    keyWord_work top.1 ix left right closed x (I+2) J T (fun x=>(H x).1.trans (by omega)) (fun x=>(H x).2)
  let w:=collectKeys key r.1
  have Wd:=collectKeys_work key r.1 W' K' (fun x=>(KX x).1) (fun x=>(KX x).2)
  let ss:=sortedKeys w.1
  have SS:=sortedKeys_work w.1 W' Wd.2.1
  have SL : ss.1.length≤Q:=SS.1.trans_eq Wd.1
  let out:=terminalBinsOrder d r.1 key ss.1
  have O:=terminalBinsOrder_work d r.1 key ss.1 W' K' D (fun x=>(KX x).1) (fun x=>(KX x).2) cd SS.2.1
  refine ⟨R.1,O.1.trans (Nat.mul_le_mul_right _ SL),?_⟩
  have rC : r.2≤1+rows.length*(K+3):=R.2
  have vC : v.2≤1+Q*(J+2):=V.2.2
  have pC : p.2≤1+Q*(20*I+4):=by
    have H:=P.2
    rw [show v.1.length=Q from V.1] at H
    exact H
  have wC : w.2≤1+Q*(K'+2):=Wd.2.2
  have sC : ss.2≤1+Q*(2+Q*(40*W'+6)):=by
    have H:=SS.2.2
    rw [show w.1.length=Q from Wd.1] at H
    exact H
  have oC : out.2≤1+Q*binStepBill n Q W' K' D:=
    O.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ SL) 1)
  change r.2+v.2+p.2+top.2+w.2+ss.2+out.2+4≤_
  change _≤(1+rows.length*(K+3))+(1+Q*(J+2))+(1+Q*(20*I+4))+25*(I+3)+
    (1+Q*(K'+2))+(1+Q*(2+Q*(40*W'+6)))+(1+Q*binStepBill n Q W' K' D)+4
  omega

#print axioms terminalLane_work
end KiwiLean.R412.BitWork
