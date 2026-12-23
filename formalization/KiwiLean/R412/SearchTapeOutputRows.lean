import KiwiLean.R412.SearchTapeArray
import KiwiLean.R412.SearchTapeHomogeneous
import KiwiLean.R412.SearchTapeRoundDirection

/-! A self-contained deployable frame uses binary, tagged vertex
addresses and dense binary host-edge/vertex-pair fee rows. No returned
path, placement or fee is a functional oracle or a guessed certificate. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
variable {α:Type} {n z f v y:ℕ}

def printArray (k:ℕ) (g:Fin k→α×ℕ):List α×ℕ:=
  let p:=gather g (List.finRange k);(p.1,p.2+(k+1)*(k+2)+3)
def arrayBill (k c:ℕ):=1+k*(c+3)+(k+1)*(k+2)+3
theorem printArray_size (k:ℕ) (g:Fin k→α×ℕ):(printArray k g).1.length=k:=by
  simp [printArray,gather_rows]
theorem printArray_read (d:α) (k:ℕ) (g:Fin k→α×ℕ) (i:Fin k):
    (walkAt d (printArray k g).1 i).1=(g i).1:=by
  rw [walkAt_read _ _ _ ((printArray_size ..).symm ▸ i.isLt)]
  simp [printArray,gather_rows]
theorem printArray_fee (k c:ℕ) (g:Fin k→α×ℕ) (G:∀i,(g i).2≤c):
    (printArray k g).2≤arrayBill k c:=by
  have H:=gather_cost g (List.finRange k) c (fun i _=>G i);rw [List.length_finRange] at H
  exact Nat.add_le_add_right (Nat.add_le_add_right H _) 3

abbrev DiskName:=Bool×Word
def writeName :Fin n⊕Fin z→DiskName×ℕ
  | .inl i=>let s:=emitSmall i.val;((false,s.1),s.2+2)
  | .inr i=>let s:=emitSmall i.val;((true,s.1),s.2+2)
def DiskName.address (p:DiskName):ℕ⊕ℕ:=if p.1 then Sum.inr (value p.2) else Sum.inl (value p.2)
def interpretedName (u:Fin n⊕Fin z):ℕ⊕ℕ:=Sum.map Fin.val Fin.val u
theorem writeName_read (u:Fin n⊕Fin z):(writeName u).1.address=interpretedName u:=by
  cases u <;>simp [writeName,DiskName.address,interpretedName,emitSmall_number]
def nameBill (n z:ℕ):=32*(n+z+2)^2+2
theorem writeName_fee (u:Fin n⊕Fin z):(writeName u).2≤nameBill n z:=by
  cases u with
  | inl i=>exact Nat.add_le_add_right ((emitSmall_work i.val).2.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by have a:=i.isLt;omega) _))) 2
  | inr i=>exact Nat.add_le_add_right ((emitSmall_work i.val).2.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by have a:=i.isLt;omega) _))) 2

def writePath (p:List (Fin n⊕Fin z)×ℕ):List DiskName×ℕ:=
  let a:=gather writeName p.1;(a.1,p.2+a.2+3)
theorem writePath_read (p:List (Fin n⊕Fin z)×ℕ):
    (writePath p).1.map DiskName.address=p.1.map interpretedName:=by simp [writePath,gather_rows,List.map_map,Function.comp_def,writeName_read]
theorem writePath_fee (p:List (Fin n⊕Fin z)×ℕ) {P K:ℕ} (a:p.1.length≤P) (b:p.2≤K):
    (writePath p).2≤K+(1+P*(nameBill n z+3))+3:=by
  have H:=(gather_cost writeName p.1 (nameBill n z) (fun i _=>writeName_fee i)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ a) 1)
  exact Nat.add_le_add_right (Nat.add_le_add b H) 3

def writePlace (g:Fin v→(Fin n⊕Fin z)×ℕ):=printArray v fun i=>
  let x:=g i;let q:=writeName x.1;(q.1,x.2+q.2+3)
theorem writePlace_read (g:Fin v→(Fin n⊕Fin z)×ℕ) (u:Fin v):
    DiskName.address (walkAt (false,[]) (writePlace g).1 u).1=interpretedName (g u).1:=
  (congrArg DiskName.address (printArray_read (false,[]) v (fun i=>let r:=g i;let q:=writeName r.1;(q.1,r.2+q.2+3)) u)).trans (writeName_read _)
theorem writePlace_fee (g:Fin v→(Fin n⊕Fin z)×ℕ) (k:ℕ) (H:∀u,(g u).2≤k):
    (writePlace g).2≤arrayBill v (k+nameBill n z+3):=
  printArray_fee _ _ _ fun i=>Nat.add_le_add_right (Nat.add_le_add (H i) (writeName_fee (g i).1)) 3

def writeFee (p:ℕ×ℕ):Word×ℕ:=let a:=emitSmall p.1;(a.1,p.2+a.2+2)
theorem writeFee_read (p:ℕ×ℕ):value (writeFee p).1=p.1:=emitSmall_number _
theorem writeFee_fee (p:ℕ×ℕ) {C K:ℕ} (hp:p.1≤C) (h:p.2≤K):
    (writeFee p).2≤K+32*(C+2)^2+2:=Nat.add_le_add_right (Nat.add_le_add h
      ((emitSmall_work _).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hp _) _)))) 2

abbrev DiskMatrix:=List (List Word)
def writeBlock {x y:ℕ} (r:Fin x→Fin y→ℕ×ℕ):DiskMatrix×ℕ:=printArray x fun i=>printArray y fun j=>writeFee (r i j)
def DiskMatrix.read (a:DiskMatrix) (i j:ℕ):ℕ:=value (walkAt [] (walkAt [] a i).1 j).1
theorem writeBlock_read {x y:ℕ} (r:Fin x→Fin y→ℕ×ℕ) (i:Fin x) (j:Fin y):
    (writeBlock r).1.read i j=(r i j).1:=by unfold DiskMatrix.read writeBlock;rw [printArray_read,printArray_read,writeFee_read]
theorem writeBlock_fee {x y:ℕ} (r:Fin x→Fin y→ℕ×ℕ) (C K:ℕ) (F:∀i j,(r i j).1≤C ∧ (r i j).2≤K):
    (writeBlock r).2≤arrayBill x (arrayBill y (K+32*(C+2)^2+2)):=
  printArray_fee _ _ _ fun i=>printArray_fee _ _ _ fun j=>writeFee_fee _ (F i j).1 (F i j).2
#print axioms writeBlock_read
#print axioms writeBlock_fee
#print axioms writePath_read
#print axioms writePlace_fee
end KiwiLean.R412.BitWork
