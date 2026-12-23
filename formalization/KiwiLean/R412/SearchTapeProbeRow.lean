import KiwiLean.R412.PathCertificate
import KiwiLean.R412.SearchTapePivot
import KiwiLean.R412.SearchTapeRoundDirection
import KiwiLean.R412.SearchTapeAffine
import KiwiLean.R412.SearchTapeAddress

/-! A violated shortest-path panel is returned as its actual signed
multiplicity vector; duplicate columns, including the target column in
the selected walk, are preserved. No separating hyperplane is advice. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive
variable {m:ℕ}

def ordinalEq (a b:Fin m):=eqAddr a.val b.val
theorem ordinalEq_true (a b:Fin m): (ordinalEq a b).1=true ↔ a=b:=
  (eqAddr_read ..).1.trans Fin.ext_iff.symm
theorem ordinalEq_fee (a b:Fin m): (ordinalEq a b).2≤2*m+2:=
  (eqAddr_read a.val b.val).2.trans (by have H:=b.isLt;omega)

def countCoord (t:Fin m) (l:List (Fin m)) (i:Fin m) :=
  let v:=marked ordinalEq i l;let z:=emitSmall v.1.length
  let e:=ordinalEq t i;let q:=minusQ (if e.1 then bitsOf 1 else zeroTape) (integral z.1)
  (q.1,v.2+v.1.length+z.2+e.2+q.2+5)

theorem rowCount (t i:Fin m) (l:List (Fin m)) : row t l i=unit t i-(l.count i:ℚ) := by
  induction l with
  | nil=>simp [row]
  | cons j l ih=>
    change row t l i-unit j i=_
    rw [ih];by_cases h:j=i
    · subst j;simp [unit];ring
    simp [unit,h,List.count_cons_of_ne h]

theorem countCoord_read (t:Fin m) (l:List (Fin m)) (i:Fin m) :
    CertifiedTape (countCoord t l i).1 ∧ (countCoord t l i).1.read=row t l i := by
  let v:=marked ordinalEq i l;let z:=emitSmall v.1.length;let e:=ordinalEq t i
  let a:=if e.1 then bitsOf 1 else zeroTape
  have P:a.valid ∧ a.read=unit t i := by
    by_cases h:t=i
    · rw [show a=bitsOf 1 from ite_eq_left ((ordinalEq_true ..).mpr h)]
      exact ⟨bitsOf_valid 1,(bitsOf_read 1).trans (ite_eq_left h).symm⟩
    rw [show a=zeroTape from ite_eq_right (mt (ordinalEq_true ..).mp h)]
    exact ⟨zeroTape_ok.2.1,zeroTape_ok.1.trans (ite_eq_right h).symm⟩
  refine ⟨certified_plus ..,?_⟩
  change (minusQ a (integral z.1)).1.read=_
  rw [minusQ_read P.1 (integral_valid _),P.2,integral_read,emitSmall_number,marked_read _ ordinalEq_true,rowCount]

def rowWord (t:Fin m) (l:List (Fin m)):=tabulate (countCoord t l)

theorem rowWord_exact (t:Fin m) (l:List (Fin m)) : (rowWord t l).1.ok ∧ (rowWord t l).1.point=row t l := by
  refine ⟨?_,?_⟩
  · intro j;unfold rowWord;rw [fetch_tabulate];exact (countCoord_read ..).1
  funext j;unfold rowWord TapeRow.point;rw [fetch_tabulate];exact (countCoord_read ..).2

def countCoordBill (m L:ℕ):=(1+L*((2*m+2)+3))+L+32*(L+2)^2+(2*m+2)+qUnit (L+2)+5

theorem countCoord_fee (t:Fin m) (l:List (Fin m)) (i:Fin m) :
    (countCoord t l i).2≤countCoordBill m l.length := by
  let v:=marked ordinalEq i l;let z:=emitSmall v.1.length;let e:=ordinalEq t i
  let a:=if e.1 then bitsOf 1 else zeroTape
  have L:v.1.length≤l.length:=marked_length .. 
  have C:v.2≤1+l.length*((2*m+2)+3):=marked_work ordinalEq _ ordinalEq_fee i l
  have zc:z.2≤32*(l.length+2)^2:=(emitSmall_work v.1.length).2.trans (by gcongr)
  have w:(integral z.1).width≤l.length+2:=by
    change max z.1.length 1≤_;exact max_le ((emitSmall_work _).1.trans (by omega)) (by omega)
  have aw:a.width≤l.length+2:=by
    by_cases H:e.1=true
    · rw [show a=bitsOf 1 from ite_eq_left H];exact (show (bitsOf 1).width=1 by decide) ▸ (by omega)
    rw [show a=zeroTape from ite_eq_right H,zeroTape_ok.2.2];omega
  have q:=(addQ_work a (flipQ (integral z.1)) aw (show (flipQ (integral z.1)).width≤_ from w))
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add C L) zc) (ordinalEq_fee t i)) q) 5

theorem rowWord_fee (t:Fin m) (l:List (Fin m)) : (rowWord t l).2≤
    (1+m*(countCoordBill m l.length+3))+(m+1)*(m+2)+3 := by
  have H:=gather_cost (countCoord t l) (List.finRange m) _ (fun j _=>countCoord_fee t l j)
  rw [List.length_finRange] at H;exact Nat.add_le_add_right (Nat.add_le_add_right H _) 3

#print axioms rowWord_exact
#print axioms rowWord_fee
end KiwiLean.R412.BitWork
