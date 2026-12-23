import KiwiLean.R412.SearchTapeColourWire

/-! A uniform bit bill for every actual retained profile (not just one
chosen geometric chart). Equal breakpoints, empty labels and arbitrary
signed weights are all covered by the same budget. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Threshold
variable {X I:Type}

def profileCap (r w:ℕ):=3*(w+trimCap (2*r+1) w)+1
def profileFee (r w:ℕ):=trimFee r (2*r+1) w+qUnit (w+trimCap (2*r+1) w)+3

attribute [local irreducible] retainedWord markGrid

set_option maxHeartbeats 260000 in
theorem profileWord_fee {rows:List (I×MarkRecord)} {D:Marking I ℚ} (H:MarkInputs rows D)
    (a b B s x:Fraction) (w:ℕ) (W:1≤w) (A:a.valid ∧ a.width≤w) (U:b.valid ∧ b.width≤w)
    (C:B.valid ∧ B.width≤w) (Z:x.valid ∧ x.width≤w) (ss:s.width≤w) (R:∀p∈rows,p.2.fits w) :
    (profileWord rows a b B s x).1.width≤profileCap rows.length w ∧
    (profileWord rows a b B s x).2≤profileFee rows.length w := by
  let r:=rows.length;let g:=(markGrid a b (rows.map Prod.snd)).1.length;let v:=retainedWord rows a b B x
  have P:=retainedWord_fee H a b B x w W A U C Z R
  change g≤2*r+1 ∧ v.1.width≤trimCap g w ∧ v.2≤trimFee r g w at P
  have len:=P.1
  have V:v.1.width≤trimCap (2*r+1) w:=P.2.1.trans (by unfold trimCap sumCap;gcongr)
  have T:v.2≤trimFee r (2*r+1) w:=P.2.2.trans (by
    dsimp only [trimFee,keptFee,sumVisit,predCap,sumCap,qUnit];gcongr)
  let c:=w+trimCap (2*r+1) w
  have Wv:v.1.width≤c := V.trans (Nat.le_add_left _ _)
  have Ws:s.width≤c:=ss.trans (Nat.le_add_right _ _)
  exact ⟨raw_prod_width Ws Wv,Nat.add_le_add_right (Nat.add_le_add T (mulQ_work s v.1 Ws Wv)) 3⟩

def paintWidth (r w:ℕ):=profileCap r (w+cutsWidth w)
def paintCharge (n r w k:ℕ):=(1+r*(recCap n w k+3))+cutsFee w+k+profileFee r (w+cutsWidth w)+5

attribute [local irreducible] thresholds CellExpr.run CellExpr.limits

set_option maxHeartbeats 260000 in
theorem colourWire_fee (B:Bump.Exact.Weights I X) (mass:I→Fraction×ℕ) (point:I→X→Bool×ℕ)
    (f:X→Fraction×ℕ) (F:X→ℚ) (xs:List X) (z:X) (names:List I) (s ε K:Fraction) (x:X) (w k:ℕ)
    (ww:1≤w) (sw:s.width≤w) (ev:ε.valid ∧ ε.width≤w) (kv:K.valid ∧ K.width≤w)
    (N:names.Nodup) (labels:∀i,i∈names ↔ i∈B.labels) (cover:∀q,q∈xs)
    (scalar:∀i∈names,(mass i).1.valid ∧ (mass i).1.read=B.mass i ∧ (mass i).1.width≤w ∧ (mass i).2≤k)
    (test:∀i∈names,∀u,((point i u).1=true ↔ u∈B.points i) ∧ (point i u).2≤k)
    (coord:∀u,(f u).1.valid ∧ (f u).1.read=F u ∧ (f u).1.width≤w ∧ (f u).2≤k) :
    (colourWire mass point f xs z names s ε K x).1.width≤paintWidth names.length w ∧
    (colourWire mass point f xs z names s ε K x).2≤paintCharge xs.length names.length w k := by
  let q:=markSeeds mass point f xs z names;let t:=thresholds ε K
  have Z:=markSeeds_spec B mass point f F xs z names N labels cover
    (fun i hi=>⟨(scalar i hi).1,(scalar i hi).2.1⟩) (fun i hi u=>(test i hi u).1)
    (fun u=>⟨(coord u).1,(coord u).2.1⟩)
  have P:=markSeeds_fee mass point f xs z names w k (fun i hi=>(scalar i hi).2.2)
    (fun i hi u _=>(test i hi u).2) (fun u=>⟨(coord u).1,(coord u).2.2⟩)
  have count:q.1.length=names.length:=by change (gather _ names).1.length=_;rw [gather_rows,List.length_map]
  obtain ⟨A,B',C,df⟩:=thresholds_spec ε K w ww ev kv
  let v:=w+cutsWidth w
  have W:w≤v:=Nat.le_add_right ..;have D:cutsWidth w≤v:=Nat.le_add_left ..
  have H (p) (hp:p∈q.1) : p.2.fits v:=by
    have e:=P.2 p hp;exact ⟨e.1.trans W,e.2.1.trans W,e.2.2.trans W⟩
  have V:=profileWord_fee Z t.1.1 t.1.2.1 t.1.2.2 s (f x).1 v (ww.trans W)
    ⟨A.1,A.2.2.trans D⟩ ⟨B'.1,B'.2.2.trans D⟩ ⟨C.1,C.2.2.trans D⟩
    ⟨(coord x).1,(coord x).2.2.1.trans W⟩ (sw.trans W) H
  rw [count] at V
  exact ⟨V.1,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add P.1 df) (coord x).2.2.2) V.2) 5⟩

#print axioms profileWord_fee
#print axioms colourWire_fee
end KiwiLean.R412.BitWork
