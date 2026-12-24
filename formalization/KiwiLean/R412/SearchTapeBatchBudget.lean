import KiwiLean.R412.SearchTapeBatchDraw

/-! All-in batch amount: physical random-word reads, centre ballots,
materialization + addressing of the name table, literal near/small guards,
and extraction of the accepted saturated colour and padding records. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
variable {X:Type} {M t:ℕ}

def shareWidth (M w:ℕ):=3*(w+8*M+3)+1
def shareFee (M w:ℕ):=8*M+32*(8*M+2)^2+invBill (8*M+1)+qUnit (w+8*M+3)+5

theorem shareRadius_fee (M w:ℕ) (u:Fraction) (U:u.width≤w) :
    (shareRadius M u).1.width≤shareWidth M w ∧ (shareRadius M u).2≤shareFee M w := by
  let z:=emitSmall (8*M);let s:=invQ (integral z.1)
  have Z:=emitSmall_work (8*M)
  have W:(integral z.1).width≤8*M+1 := max_le Z.1 (by change 1≤8*M+1;omega)
  have V:=inv_limits (integral z.1) W
  let a:=w+8*M+3
  have K:s.1.width≤a:=V.1.trans (by dsimp only [a];omega)
  have C:u.width≤a:=U.trans (by dsimp only [a];omega)
  exact ⟨raw_prod_width C K,Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left Z.2 _) V.2) (mulQ_work u s.1 C K)) 5⟩

theorem distanceTest_fee (flag:Bool) (d:X→X→Fraction×ℕ) (p:Fraction) (x y:X) (w k:ℕ)
    (P:p.width≤w) (D:(d x y).1.width≤w) (K:(d x y).2≤k) :
    (distanceTest flag d p x y).2≤k+compareFee w+3 := by
  cases flag with
  | false=>exact Nat.add_le_add_right (Nat.add_le_add K (leQ_work _ _ D P)) 3
  | true=>exact Nat.add_le_add_right (Nat.add_le_add K (leQ_work _ _ P D)) 3

def oneNameFee (n M e:ℕ) := 1+(M*n)*(e+3)
def oneReadFee (n M v k e:ℕ) := 2*oneNameFee n M e+e+3+k+compareFee v+3

def batchFee (n M w c k e:ℕ) :=
  let v:=shareWidth M w;let read:=oneReadFee n M v k e
  shareFee M w+(M+1)*(M+2)+3*M*n+(1+(M*n)*(voteBill n M v c k+5))+
    (partitionBill n M read+splitBill n M read+3)+6

theorem batchDraw_fee (hm:0<M) (xs:List X) (root:X) (eq:X→X→Bool×ℕ) (tag:Fin M×X→Fin M×X→Bool×ℕ)
    (U:Fraction) (coins:Fin M→X→Word×ℕ) (d:X→X→Fraction×ℕ) (w c k e:ℕ)
    (W:U.width≤w) (C:∀i x,(coins i x).1.length≤M+5 ∧ (coins i x).2≤c)
    (D:∀x y,(d x y).1.width≤w ∧ (d x y).2≤k) (E:∀x y,(eq x y).2≤e) (T:∀a b,(tag a b).2≤e) :
    (batchDraw hm xs root eq tag U coins d).2≤batchFee xs.length M w c k e := by
  let n:=xs.length;let p:=shareRadius M U;let v:=shareWidth M w
  let table:=voteTable p.1 xs coins d;let name:=readName table.1 tag root
  let b:=oneNameFee n M e;let a:=oneReadFee n M v k e
  obtain ⟨pw,pc⟩:=shareRadius_fee M w U W
  have wv:w≤v := by dsimp [v,shareWidth];omega
  have F (x y:X) : (d x y).1.width≤v:=(D x y).1.trans wv
  have votes:=tabKeys_cost (voted p.1 xs coins d) ((List.finRange M) ×ˢ xs)
    (voteBill n M v c k) (fun key _=>voted_work p.1 xs coins d v c k pw
      (fun i x=>(C i x).2) (fun i x=>(C i x).1) F (fun x y=>(D x y).2) key)
  rw [List.length_product,List.length_finRange] at votes
  have cost (i:Fin M) (x:X) : (name i x).2≤b := by
    have H:=firstCell_cost tag e T root (i,x) table.1
    rwa [show table.1.length=M*n from voteTable_size ..] at H
  have short:b≤a:=by dsimp [a,oneReadFee,b];omega
  have named (i:Fin M) (x y:X) : (namedAt name eq i x y).2≤a := by
    have Z:=cost i x;have Y:=E (name i x).1 y
    change (name i x).2+(eq (name i x).1 y).2+2≤_;dsimp only [a,oneReadFee];change (name i x).2≤oneNameFee n M e at Z;omega
  have same (i:Fin M) (x y:X) : (sameAt name eq i x y).2≤a := by
    have Z:=cost i x;have Y:=cost i y;have H:=E (name i x).1 (name i y).1
    change (name i x).2+(name i y).2+(eq (name i x).1 (name i y).1).2+3≤_
    change (name i x).2≤oneNameFee n M e at Z;change (name i y).2≤oneNameFee n M e at Y
    dsimp only [a,oneReadFee];omega
  have dc:k+compareFee v+3≤a := by dsimp [a,oneReadFee];omega
  have Z:=drawStore_cost hm xs name (namedAt name eq) (sameAt name eq) (distanceTest false d p.1)
    (distanceTest true d U) a (fun i x=>(cost i x).trans short) named same
    (fun x y=>(distanceTest_fee false d _ x y v k pw (F x y) (D x y).2).trans dc)
    (fun x y=>(distanceTest_fee true d _ x y v k (W.trans wv) (F x y) (D x y).2).trans dc)
  exact Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right pc _) _) votes) Z) 6

theorem firstBatch_fee (hm:0<M) (xs:List X) (root:X) (eq:X→X→Bool×ℕ) (tag:Fin M×X→Fin M×X→Bool×ℕ)
    (U:Fraction) (coins:Fin t→Fin M→X→Word×ℕ) (d:X→X→Fraction×ℕ) (w c k e:ℕ)
    (W:U.width≤w) (C:∀j i x,(coins j i x).1.length≤M+5 ∧ (coins j i x).2≤c)
    (D:∀x y,(d x y).1.width≤w ∧ (d x y).2≤k) (E:∀x y,(eq x y).2≤e) (T:∀a b,(tag a b).2≤e) :
    (firstBatch hm xs root eq tag U coins d).2≤1+t*(batchFee xs.length M w c k e+3)+(t+1)*(t+2)+3 := by
  have H:=firstSuccess_work (fun i=>batchDraw hm xs root eq tag U (coins i) d) (List.finRange t)
    (batchFee xs.length M w c k e)
    (fun i _=>batchDraw_fee hm xs root eq tag U (coins i) d w c k e W (C i) D E T)
  rw [List.length_finRange] at H
  exact Nat.add_le_add_right (Nat.add_le_add_right H _) 3

#print axioms batchDraw_fee
#print axioms firstBatch_fee
end KiwiLean.R412.BitWork
