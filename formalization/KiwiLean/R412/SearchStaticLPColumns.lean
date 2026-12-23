import KiwiLean.R412.RationalRows
import KiwiLean.R412.SearchSignedWords
import KiwiLean.R412.SearchForestSerialTape
import KiwiLean.R412.SearchForestActualDeck
/-! Read physical LP column addresses by a scan of the actual printed
alphabet, not a choice of finite equivalence. Turn every sparse occurrence
into a signed little-endian word using an actual bit adder and subtractor. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive BitWork ForestMeter
variable {A:Type} {m:ℕ}
def scanIdx [DecidableEq A] (a:A) (cost:ℕ) : List A→ℕ×ℕ
  | [] => (0,1)
  | b::bs => if a=b then (0,cost+3) else let z:=scanIdx a cost bs;(z.1+1,z.2+cost+4)
theorem scanIdx_val [DecidableEq A] (a:A) (c:ℕ) (as:List A) :
    (scanIdx a c as).1=as.idxOf a := by
  induction as with
  | nil => rfl
  | cons b bs ih =>
    by_cases h:a=b
    · subst b;simp [scanIdx]
    simp [scanIdx,h,ih,Ne.symm h]
theorem scanIdx_cost [DecidableEq A] (a:A) (c:ℕ) (as:List A) :
    (scanIdx a c as).2≤1+as.length*(c+4) := by
  induction as with
  | nil => simp [scanIdx]
  | cons b bs ih =>
    rw [List.length_cons,Nat.succ_mul];by_cases h:a=b <;> simp only [scanIdx,h,ite_false,ite_true] <;> omega
theorem scanIdx_number [Printed A] [Fintype A] [DecidableEq A] (h:Fintype.card A=m) (a:A) (c:ℕ) :
    (scanIdx a c (Printed.list A)).1=(Printed.numbering h a).val := scanIdx_val ..

/-- Every equality inspection is between two actual addresses in Fin m.
The conservative m+3 toll covers reading their full labels. -/
def countBits (j:Fin m) : List (Fin m)→Word×ℕ
  | [] => ([],1)
  | k::ks => let t:=countBits j ks
             if k=j then let s:=plus t.1 [true];(s.1,t.2+s.2+m+5)
             else (t.1,t.2+m+4)
theorem countBits_val (j:Fin m) (l:List (Fin m)) : value (countBits j l).1=l.count j := by
  induction l with
  | nil => rfl
  | cons k ks ih =>
    by_cases h:k=j
    · subst k;simp [countBits,plus_value,ih,value]
    simp [countBits,h,ih]
theorem countBits_budget (j:Fin m) (l:List (Fin m)) :
    (countBits j l).1.length≤l.length+1 ∧
    (countBits j l).2≤1+l.length*(25*(l.length+3)+m+8) := by
  induction l with
  | nil => simp [countBits]
  | cons k ks ih =>
    let t:=countBits j ks
    have H:=plus_size t.1 [true];change _=max t.1.length 1+1 ∧ (plus t.1 [true]).2≤25*(t.1.length+1+1) at H
    have W:t.1.length≤ks.length+1:=ih.1;have C:t.2≤1+ks.length*(25*(ks.length+3)+m+8):=ih.2
    have M:ks.length*(25*(ks.length+3)+m+8)≤ks.length*(25*(ks.length+1+3)+m+8):=Nat.mul_le_mul_left _ (by omega)
    rw [List.length_cons,Nat.succ_mul];by_cases h:k=j
    · simp only [countBits,h,ite_true];change (plus t.1 [true]).1.length≤_ ∧ t.2+(plus t.1 [true]).2+m+5≤_;omega
    · simp only [countBits,h,ite_false];change t.1.length≤_ ∧ t.2+m+4≤_;omega
def columnBits (p q:List (Fin m)) (j:Fin m) :=
  let u:=countBits j p;let v:=countBits j q;let s:=difference u.1 v.1
  (s.1,u.2+v.2+s.2+5)
theorem columnBits_val (a:SparseRow m) (j:Fin m) : ((columnBits a.left a.right j).1.read:ℚ)=a.coeff j := by
  simp only [columnBits,difference_value,countBits_val,Int.cast_sub,Int.cast_natCast,SparseRow.coeff]
def colCap (m l:ℕ) := 2*(1+l*(25*(l+3)+m+8))+65*(2*(l+1)+1)+5
theorem columnBits_work (p q:List (Fin m)) (l:ℕ) (hp:p.length≤l) (hq:q.length≤l) (j:Fin m) :
    (columnBits p q j).1.word.length≤l+1 ∧ (columnBits p q j).2≤colCap m l := by
  have P:=countBits_budget j p;have Q:=countBits_budget j q;have S:=difference_limits (countBits j p).1 (countBits j q).1
  have Cp:p.length*(25*(p.length+3)+m+8)≤l*(25*(l+3)+m+8):=by gcongr
  have Cq:q.length*(25*(q.length+3)+m+8)≤l*(25*(l+3)+m+8):=by gcongr
  change (difference _ _).1.word.length≤_ ∧ (countBits j p).2+(countBits j q).2+(difference _ _).2+5≤_
  unfold colCap;omega
def writeCoeffs (p q:List (Fin m)) :=
  let v:=physicalRange m;let a:=wholeList (columnBits p q) v.1
  (a.1,v.2+a.2+3)
theorem writeCoeffs_val (a:SparseRow m) :
    (writeCoeffs a.left a.right).1.map (fun p=>(p.1,(p.2.read:ℚ)))=(List.finRange m).map (fun j=>(j,a.coeff j)) := by
  simp only [writeCoeffs,wholeList_val,physicalRange_val,List.map_map]
  apply List.map_congr_left;intro j _;exact congrArg (Prod.mk j) (columnBits_val a j)
theorem writeCoeffs_work (p q:List (Fin m)) (l:ℕ) (hp:p.length≤l) (hq:q.length≤l) :
    (writeCoeffs p q).2≤8*(m+1)^2+(1+m*(colCap m l+4))+3 := by
  have A:=wholeList_work (columnBits p q) (physicalRange m).1 _ (fun j _=>(columnBits_work p q l hp hq j).2)
  rw [physicalRange_val,List.length_finRange] at A
  change (physicalRange m).2+(wholeList _ _).2+3≤_
  exact Nat.add_le_add_right (Nat.add_le_add (physicalRange_cost _) (by simpa only [physicalRange_val] using A)) _
#print axioms scanIdx_number
#print axioms writeCoeffs_val
#print axioms writeCoeffs_work
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
