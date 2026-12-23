import KiwiLean.R412.SearchFinsetWire
import KiwiLean.R412.SearchMetadataBoardPrice
import KiwiLean.R412.SearchMetadataBoardBind
import KiwiLean.R412.SearchMetadataBoundedAny
import KiwiLean.R412.SearchStaticNatural
import KiwiLean.R412.SearchForestSerialTape
import KiwiLean.R412.RationalTerminal
import KiwiLean.R412.SearchStaticTollAlgebra
section
/-! ## SearchMetadataBoardExtrema -/
/-! Compute the minimum of a finite value-labelled table with general
(possibly repeated) physical records and a surjection to the semantic keys.
The empty-table zero is never included as a competitor in a nonempty row. -/
set_option autoImplicit false
set_option maxHeartbeats 260000
namespace KiwiLean.R412.Routing.Diagram.Search.BoardMeter
open BitWork
variable {A B:Type}
def zeroWord (_:Unit) : Fraction×ℕ := (zeroTape,1)
theorem lowRows (ls:List A) (tag:A→B) (S:Finset B) (F:A→Fraction×ℕ) (Q:B→ℚ)
    (H:∀b,b∈S ↔ ∃a∈ls,tag a=b) (V:∀a∈ls,(F a).1.valid ∧ (F a).1.read=Q (tag a)) :
    (extreme false zeroWord F ls).1.read=if h:S.Nonempty then S.inf' h Q else 0 := by
  classical
  cases ls with
  | nil=>
    have h:¬S.Nonempty:=by rintro ⟨i,hi⟩;simpa only [List.not_mem_nil,false_and,exists_false] using (H i).mp hi
    rw [dite_eq_right h];exact zeroTape_ok.1
  | cons a r=>
    have seen (u:A) (m:u∈a::r):tag u∈S:=(H _).2 ⟨u,m,rfl⟩
    have nonempty:S.Nonempty:=⟨tag a,seen a List.mem_cons_self⟩
    rw [dite_eq_left nonempty]
    obtain ⟨u,hu,vu,lo⟩:=extreme_nonempty false zeroWord F a r (fun z hz=>(V z hz).1)
    apply le_antisymm
    · apply Finset.le_inf';intro p hp
      obtain ⟨q,hq,rfl⟩:=(H p).1 hp
      exact (lo q hq).trans_eq (V q hq).2
    · rw [vu,(V u hu).2];exact Finset.inf'_le Q (seen u hu)
theorem highAll [Fintype B] [Nonempty B] (js:List B) (J:∀j,j∈js) (f:B→Fraction×ℕ) (q:B→ℚ)
    (V:∀j,(f j).1.valid ∧ (f j).1.read=q j) :
    (extreme true zeroWord f js).1.read=Finset.univ.sup' Finset.univ_nonempty q := by
  have E:=extreme_high (S:=Finset.univ) zeroWord f js (fun j=>⟨fun _=>Finset.mem_univ _,fun _=>J _⟩)
    (fun j _=>(V j).1)
  have D:(fun i=>(f i).1.read)=q:=funext (fun j=>(V j).2)
  simpa only [D,dite_eq_left Finset.univ_nonempty] using E
theorem extreme_fits (h:Bool) (f:A→Fraction×ℕ) (l:List A) (W:ℕ)
    (Z:zeroTape.width≤W) (F:∀x∈l,(f x).1.valid ∧ (f x).1.width≤W):
    (extreme h zeroWord f l).1.valid ∧ (extreme h zeroWord f l).1.width≤W :=
  ⟨extreme_holds h _ _ l Fraction.valid (certified_bits 0).1 (fun i hi=>⟨(F i hi).1,(F i hi).1⟩),
   extreme_holds h _ _ l (fun z=>z.width≤W) Z F⟩
#print axioms lowRows
#print axioms highAll
end KiwiLean.R412.Routing.Diagram.Search.BoardMeter
end

section
/-! ## SearchMetadataBoardRun -/
/-! Compute the live profile minimum, suppression bit and true joint path
objective from the frozen chart. The outer route is shared by every
direction before the inner maximum. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 450000
namespace KiwiLean.R412.Routing.Diagram.Search.BoardMeter
open BitWork Bump.Exact ForestMeter
variable {X L E J:Type} (Z:Board X L E) (get:X→X→Records X L E×ℕ)
def profileRead (get:X→X→Records X L E×ℕ) (d:E→X→X→Fraction×ℕ) (b:Fraction×ℕ) (x y:X) :=
  let v:=get x y;let t:=extreme false zeroWord (splitPrice d b) v.1;(t.1,v.2+t.2+3)
def oneBlock (d:E→X→X→Fraction×ℕ) (lam:Fraction×ℕ) (p:Entry X L E) :=
  let t:=priceTape d p.2.1;let q:=leQ t.1 lam.1
  (p.2.2&&q.1,t.2+lam.2+q.2+4)
def blockRead (get:X→X→Records X L E×ℕ) (xs:List X) (d:E→X→X→Fraction×ℕ) (lam:Fraction×ℕ) (x:X) :=
  anyQ (fun y=>let rows:=get x y;let v:=anyQ (oneBlock d lam) rows.1;(v.1,rows.2+v.2+3)) xs
def vectorPrice (js:List J) (d:J→E→X→X→Fraction×ℕ) (b:Fraction×ℕ) (p:Entry X L E) :=
  extreme true zeroWord (fun i=>splitPrice (d i) b p) js
def jointRead (get:X→X→Records X L E×ℕ) (js:List J) (d:J→E→X→X→Fraction×ℕ) (b:Fraction×ℕ)
    (old:X→X→Fraction×ℕ) (x y:X) :=
  let q:=get x y;let v:=extreme false zeroWord (vectorPrice js d b) q.1
  let a:=old x y;let f:=highQ a.1 v.1;(f.1,q.2+v.2+a.2+f.2+5)
theorem profileRead_spec (M:Models Z get) (d:E→X→X→Fraction×ℕ) (b:Fraction×ℕ) (x y:X)
    (w c:ℕ) (V:∀e a z,(d e a z).1.valid ∧ (d e a z).1.width≤w ∧ (d e a z).2≤c)
    (B:b.1.width≤w) (C:b.2≤c) :
    (profileRead get d b x y).1.read=Z.profile (fun e a z=>(d e a z).1.read) b.1.read x y := by
  apply lowRows (get x y).1 Prod.fst (Z.routes x y) _ _ (M.keys x y)
  intro p hp
  have P:=splitPrice_spec d b p w c V B C
  exact ⟨P.1,P.2.1.trans (congrArg (fun z=>Board.price z _ / b.1.read) (M.pieces x y p hp))⟩
theorem blockRead_spec [Fintype X] (M:Models Z get) (xs:List X) (H:∀u,u∈xs) (d:E→X→X→Fraction×ℕ)
    (lam:Fraction×ℕ) (L0:lam.1.valid) (w c:ℕ)
    (V:∀e a z,(d e a z).1.valid ∧ (d e a z).1.width≤w ∧ (d e a z).2≤c) (x:X) :
    (blockRead get xs d lam x).1=true ↔ x∈Z.mask (fun e a z=>(d e a z).1.read) lam.1.read := by
  simp only [blockRead,anyQ_iff,H,true_and,Board.mask,Finset.mem_filter,Finset.mem_univ,oneBlock,Bool.and_eq_true]
  apply exists_congr;intro y
  constructor
  · rintro ⟨p,hp,ht,le⟩
    have key:=(M.keys x y p.1).2 ⟨p,hp,rfl⟩
    have P:=(priceTape_spec d p.2.1 w c V).1
    rw [M.pieces x y p hp] at P
    exact ⟨p.1,key,P ▸ (leQ_read (priceTape_valid d p.2.1 (fun e a z=>(V e a z).1)) L0).1 le,
      (M.trigger x y p hp) ▸ ht⟩
  · rintro ⟨q,hq,le,ht⟩
    obtain ⟨p,hp,rfl⟩:=(M.keys x y q).1 hq
    have P:=(priceTape_spec d p.2.1 w c V).1
    rw [M.pieces x y p hp] at P
    exact ⟨p,hp,(M.trigger x y p hp).symm ▸ ht,
      (leQ_read (priceTape_valid d p.2.1 (fun e a z=>(V e a z).1)) L0).2 (P.symm ▸ le)⟩
theorem jointRead_spec [Fintype J] [Nonempty J] (M:Models Z get) (js:List J) (H:∀j,j∈js)
    (d:J→E→X→X→Fraction×ℕ) (b:Fraction×ℕ) (old:X→X→Fraction×ℕ) (x y:X) (w c:ℕ)
    (V:∀j e a z,(d j e a z).1.valid ∧ (d j e a z).1.width≤w ∧ (d j e a z).2≤c)
    (B:b.1.width≤w) (C:b.2≤c) (O:(old x y).1.valid) :
    (jointRead get js d b old x y).1.read=Z.joint (fun j e a z=>(d j e a z).1.read) b.1.read
      (fun a z=>(old a z).1.read) x y := by
  let u:=fun j e a z=>(d j e a z).1.read
  let p:=vectorPrice (L:=L) js d b
  have V0 (v:Entry X L E): (p v).1.valid:=extreme_holds true zeroWord _ js Fraction.valid
    (certified_bits 0).1 (fun j _=>let q:=(splitPrice_spec (d j) b v w c (V j) B C).1;⟨q,q⟩)
  have V1 (v:Entry X L E) (mem:v∈(get x y).1): (p v).1.read=Board.largest u b.1.read (Z.parts x y v.1) := by
    apply highAll js H
    intro j
    have Q:=splitPrice_spec (d j) b v w c (V j) B C
    exact ⟨Q.1,Q.2.1.trans (congrArg (fun a=>Board.price a _ / b.1.read) (M.pieces x y v mem))⟩
  have z:=lowRows (get x y).1 Prod.fst (Z.routes x y) p (fun r=>Board.largest u b.1.read (Z.parts x y r)) (M.keys x y) (fun v mem=>⟨V0 v,V1 v mem⟩)
  have F:(extreme false zeroWord p (get x y).1).1.valid:=
    extreme_holds false _ _ _ Fraction.valid (certified_bits 0).1 (fun v _=>⟨V0 v,V0 v⟩)
  exact (highQ_read O F).1.trans (congrArg (max (old x y).1.read) z)
#print axioms profileRead_spec
#print axioms blockRead_spec
#print axioms jointRead_spec
end KiwiLean.R412.Routing.Diagram.Search.BoardMeter
end

section
/-! ## SearchMetadataBoardFee -/
/-! Global bit bills for each of the three live board readers. The
cardinality and word sizes are genuine maxima for the already-stored
board, not costs per unevaluated transition relation. -/
set_option autoImplicit false
set_option maxHeartbeats 420000
namespace KiwiLean.R412.Routing.Diagram.Search.BoardMeter
open BitWork Bump.Exact ForestMeter
variable {X L E J:Type}
private theorem sumBill_mono {l s:ℕ} (h:l≤s) (w c:ℕ) : sumBill l w c≤sumBill s w c := by
  unfold sumBill qUnit sumCap;gcongr
private theorem width_mono {l s:ℕ} (h:l≤s) (w:ℕ) : priceWidth l w≤priceWidth s w := by
  unfold priceWidth sumCap;gcongr
private theorem divBill_mono {l s:ℕ} (h:l≤s) (w c:ℕ) : divideBill l w c≤divideBill s w c := by
  unfold divideBill;apply Nat.add_le_add_right
  apply Nat.add_le_add (Nat.add_le_add_right (sumBill_mono h w c) c)
  unfold quotCap invBill qUnit sumCap;gcongr
private theorem cost_mono {l s:ℕ} (h:l≤s) (w c:ℕ) : extentCap l w c≤extentCap s w c := by
  unfold extentCap;gcongr
def boardWidth (s w:ℕ):=priceWidth s w + w + 1
def partFee (s w c:ℕ):=divideBill s w c+1
def routeFee (s w c:ℕ):=extentCap s (boardWidth s w) (partFee s w c)
private theorem splitFits (d:E→X→X→Fraction×ℕ) (b:Fraction×ℕ) (p:Entry X L E)
    (s w c:ℕ) (h:p.2.1.length≤s)
    (V:∀e x y,(d e x y).1.valid ∧ (d e x y).1.width≤w ∧ (d e x y).2≤c)
    (B:b.1.width≤w) (C:b.2≤c): (splitPrice d b p).1.valid ∧
    (splitPrice d b p).1.width≤boardWidth s w ∧ (splitPrice d b p).2≤partFee s w c := by
  have P:=splitPrice_spec d b p w c V B C
  have H:=(P.2.2.1.trans (width_mono h w))
  have J:=(P.2.2.2.trans (divBill_mono h w c))
  exact ⟨P.1,by unfold boardWidth;omega,by unfold partFee;omega⟩
private theorem extremeBounds {A:Type} (hi:Bool) (F:A→Fraction×ℕ) (v:List A) (s w c:ℕ)
    (Z:1≤w) (B:1≤c) (S:v.length≤s)
    (C:∀i∈v,(F i).1.valid ∧ (F i).1.width≤w ∧ (F i).2≤c):
    (extreme hi zeroWord F v).1.valid ∧ (extreme hi zeroWord F v).1.width≤w ∧
    (extreme hi zeroWord F v).2≤extentCap s w c := by
  have H:=extreme_fits hi F v w ((zeroTape_ok.2.2).le.trans Z) (fun u hu=>⟨(C u hu).1,(C u hu).2.1⟩)
  have K:=extreme_work hi zeroWord F v w c B C
  exact ⟨H.1,H.2,K.trans (cost_mono S w c)⟩
theorem profileRead_fee (get:X→X→Records X L E×ℕ) (d:E→X→X→Fraction×ℕ) (b:Fraction×ℕ)
    (s k w c:ℕ) (G:Fits get s k) (x y:X)
    (V:∀e x y,(d e x y).1.valid ∧ (d e x y).1.width≤w ∧ (d e x y).2≤c)
    (B:b.1.width≤w) (C:b.2≤c):
    (profileRead get d b x y).1.valid ∧ (profileRead get d b x y).1.width≤boardWidth s w ∧
    (profileRead get d b x y).2≤k+routeFee s w c+3 := by
  have E:=extremeBounds false (splitPrice d b) (get x y).1 s (boardWidth s w) (partFee s w c)
    (by unfold boardWidth;omega) (by unfold partFee;omega) (G.rows x y)
    (fun p hp=>splitFits d b p s w c (G.legs x y p hp) V B C)
  exact ⟨E.1,E.2.1,Nat.add_le_add_right (Nat.add_le_add (G.fee ..) E.2.2) 3⟩
def testBill (s w c:ℕ):=sumBill s w c+c+cmpCap (sumCap s w+w)+4
def blockBill (n s k w c:ℕ):=n*((k+(s*(testBill s w c+3)+2)+3)+3)+2
theorem blockRead_fee (get:X→X→Records X L E×ℕ) (xs:List X) (d:E→X→X→Fraction×ℕ)
    (lam:Fraction×ℕ) (s k w c:ℕ) (G:Fits get s k) (x:X)
    (V:∀e a z,(d e a z).1.valid ∧ (d e a z).1.width≤w ∧ (d e a z).2≤c)
    (B:lam.1.width≤w) (C:lam.2≤c) : (blockRead get xs d lam x).2≤blockBill xs.length s k w c := by
  have A (p:Entry X L E) (m:p.2.1.length≤s) : (oneBlock d lam p).2≤testBill s w c := by
    have H:=priceTape_spec d p.2.1 w c V
    have H0:sumCap p.2.1.length w≤sumCap s w:=by unfold sumCap;gcongr
    have P:=(H.2.1.trans H0).trans (Nat.le_add_right (sumCap s w) w)
    have D:=leQ_work (priceTape d p.2.1).1 lam.1 P (B.trans (Nat.le_add_left w (sumCap s w)))
    have T:(leQ (priceTape d p.2.1).1 lam.1).2≤cmpCap (sumCap s w+w):=by unfold cmpCap;omega
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (H.2.2.trans (sumBill_mono m w c)) C) T) 4
  apply anyQ_work
  intro y
  let R:=(get x y).1
  have Q : (anyQ (oneBlock d lam) R).2 ≤ R.length*(testBill s w c+3)+2 :=
    anyQ_mem_work _ _ R (fun p hp=>A p (G.legs x y p hp))
  have F:=(G.rows x y)
  exact Nat.add_le_add_right (Nat.add_le_add (G.fee x y)
    (Q.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ F) 2))) 3
def vectorFee (n s w c:ℕ):=extentCap n (boardWidth s w) (partFee s w c)
def jointBill (n s k w c:ℕ):=k+extentCap s (boardWidth s w) (vectorFee n s w c+1)+c+cmpCap (boardWidth s w)+5
theorem jointRead_fee (get:X→X→Records X L E×ℕ) (js:List J) (d:J→E→X→X→Fraction×ℕ)
    (b:Fraction×ℕ) (old:X→X→Fraction×ℕ) (s k w c:ℕ) (G:Fits get s k) (x y:X)
    (V:∀j e a z,(d j e a z).1.valid ∧ (d j e a z).1.width≤w ∧ (d j e a z).2≤c)
    (B:b.1.width≤w) (C:b.2≤c)
    (O:(old x y).1.valid ∧ (old x y).1.width≤w ∧ (old x y).2≤c):
    let v:=jointRead get js d b old x y
    v.1.valid ∧ v.1.width≤boardWidth s w ∧ v.2≤jointBill js.length s k w c := by
  let R:=(get x y).1
  let u:=vectorPrice (L:=L) js d b
  let v:=extreme false zeroWord u R
  let t:=boardWidth s w
  have t0:1≤t:=by dsimp [t,boardWidth];omega
  have Z (p:Entry X L E) (hp:p∈R): (u p).1.valid ∧ (u p).1.width≤t ∧ (u p).2≤vectorFee js.length s w c :=
    extremeBounds true _ js js.length t (partFee s w c) t0 (by unfold partFee;omega) le_rfl
      (fun j _=>splitFits (d j) b p s w c (G.legs x y p hp) (V j) B C)
  have U:=extremeBounds false u R s t (vectorFee js.length s w c+1) t0 (by omega) (G.rows x y)
    (fun z hz=>⟨(Z z hz).1,(Z z hz).2.1,(Z z hz).2.2.trans (Nat.le_succ _)⟩)
  have W:(old x y).1.width≤t:=O.2.1.trans (by dsimp [t,boardWidth];omega)
  have T:=select_cost W U.2.1
  have P: (highQ (old x y).1 v.1).1.valid ∧ (highQ (old x y).1 v.1).1.width≤t := by
    rcases (highQ_read O.1 U.1).2 with e|e
    · rw [e];exact ⟨O.1,W⟩
    · rw [e];exact ⟨U.1,U.2.1⟩
  exact ⟨P.1,P.2,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (G.fee x y) U.2.2) O.2.2) T.2) 5⟩
#print axioms profileRead_fee
#print axioms blockRead_fee
#print axioms jointRead_fee
end KiwiLean.R412.Routing.Diagram.Search.BoardMeter
end

section
/-! ## SearchMetadataBoardLevels -/
/-! Bind the metered route folds to literal Tables.profile/blocked/terminal.
Out-of-range clock queries inspect at most N+1 counter cells; the final
vector includes the radial coordinate none and all selected clock levels. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 450000
namespace KiwiLean.R412.Routing.Diagram.Search.BoardMeter
open BitWork Bump.Exact StaticMeter ForestMeter Adaptive
variable {A X I L E:Type} {N m M:ℕ} {n:E→ℕ}
def atLevel (N j:ℕ) (f:Fin (N+1)→A×ℕ) (fallback:A) : A×ℕ :=
  let v:=unaryLE (N+1) j
  if e:v.1=true then (fallback,v.2+3)
  else
    let u:Fin (N+1):=⟨j,by
      have q:¬N+1≤j:=fun hj=>e ((unaryLE_val (N+1) j).1.trans (decide_eq_true hj))
      omega⟩
    let a:=f u;(a.1,v.2+a.2+4)
theorem atLevel_val (j:ℕ) (f:Fin (N+1)→A×ℕ) (fallback:A) :
    (atLevel N j f fallback).1=if h:j≤N then (f ⟨j,Nat.lt_succ_of_le h⟩).1 else fallback := by
  by_cases h:j≤N
  · have t:(unaryLE (N+1) j).1≠true:=by
      intro ht
      have q:N+1≤j:=of_decide_eq_true ((unaryLE_val (N+1) j).1.symm.trans ht)
      omega
    simp only [atLevel,dite_eq_right t,dite_eq_left h]
  · have t:(unaryLE (N+1) j).1=true:=(unaryLE_val ..).1.trans (decide_eq_true (by omega))
    simp only [atLevel,dite_eq_left t,dite_eq_right h]
theorem atLevel_work (j:ℕ) (f:Fin (N+1)→A×ℕ) (fallback:A) (c:ℕ) (H:∀u,(f u).2≤c) :
    (atLevel N j f fallback).2≤(2*(N+1)+1)+c+4 := by
  have B:=(unaryLE_val (N+1) j).2
  unfold atLevel;dsimp only;split
  next _=>omega
  next h=>
    have s:j<N+1:=by
      by_contra ht;exact h ((unaryLE_val (N+1) j).1.trans (decide_eq_true (le_of_not_gt ht)))
    have V:=H ⟨j,s⟩;omega
def directions (N k:ℕ) :=
  let l:=physicalRange (N+1);let t:=mapRecords (@some (Fin (N+1))) l.1
  (none::t.1,l.2*(k+1)+t.2*(k+1)+4)
theorem directions_cover (N k:ℕ) (i:Option (Fin (N+1))) : i∈(directions N k).1 := by
  cases i <;>simp [directions,physicalRange_val,mapRecords_val]
theorem directions_spec (N k:ℕ) :
    (directions N k).1.length=N+2 ∧ (directions N k).2≤8*(N+2)^2*(k+1)+(4*(N+1)+1)*(k+1)+4 := by
  simp only [directions,List.length_cons,physicalRange_val,mapRecords_val,List.length_map,List.length_finRange,mapRecords_cost]
  exact ⟨trivial,Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ (physicalRange_cost (N+1))) _) _⟩
variable [DecidableEq X] (T:Tables X I L E N m n) (get:X→X→Records X L E×ℕ)
theorem tableProfile_spec (G:Models T.board get) (y:Point m) (b:Fraction×ℕ) (B:b.1.read=T.b)
    (d:Fin (N+1)→E→X→X→Fraction×ℕ) (D:∀i e x z,(d i e x z).1.read=T.normalized M y i e x z)
    (w c:ℕ) (V:∀i e a z,(d i e a z).1.valid ∧ (d i e a z).1.width≤w ∧ (d i e a z).2≤c)
    (W:b.1.width≤w) (C:b.2≤c) (j:ℕ) (x z:X):
    (atLevel N j (fun i=>profileRead get (d i) b x z) zeroTape).1.read=T.profile M y j x z := by
  rw [atLevel_val];unfold Tables.profile
  by_cases h:j≤N
  · rw [dite_eq_left h,dite_eq_left h,profileRead_spec _ _ G _ _ _ _ w c (V _) W C,B]
    simp only [D]
  · rw [dite_eq_right h,dite_eq_right h];exact zeroTape_ok.1
omit [DecidableEq X] in
theorem tableBlocked_spec [Fintype X] (G:Models T.board get) (xs:List X) (all:∀u,u∈xs) (y:Point m)
    (lam:Fraction×ℕ) (L0:lam.1.valid) (L1:lam.1.read=T.lambda M)
    (d:Fin (N+1)→E→X→X→Fraction×ℕ) (D:∀i e x z,(d i e x z).1.read=(T.strip y i e).d x z)
    (w c:ℕ) (V:∀i e a z,(d i e a z).1.valid ∧ (d i e a z).1.width≤w ∧ (d i e a z).2≤c)
    (j:ℕ) (x:X):
    (atLevel N j (fun i=>blockRead get xs (d i) lam x) false).1=true ↔ x∈T.blocked M y j := by
  rw [atLevel_val];unfold Tables.blocked;by_cases h:j≤N
  · rw [dite_eq_left h,dite_eq_left h,blockRead_spec _ _ G xs all _ lam L0 w c (V _),L1];simp only [D]
  · simp only [dite_eq_right h,Bool.false_eq_true,Finset.notMem_empty]
theorem tableTerminal_spec (G:Models T.board get) (xs:∀u,u∈T.vertices) (y:Point m)
    (S:Stage X M) (raw:E→X→ℚ) (delta:ℚ) (b:Fraction×ℕ) (B:b.1.read=T.b)
    (d:Option (Fin (N+1))→E→X→X→Fraction×ℕ)
    (D:∀i e x z,(d i e x z).1.read=T.vector M delta raw y i e x z)
    (old:X→X→Fraction×ℕ) (O:∀x z,(old x z).1.valid ∧ (old x z).1.read=S.previous x z)
    (w c k:ℕ) (V:∀i e a z,(d i e a z).1.valid ∧ (d i e a z).1.width≤w ∧ (d i e a z).2≤c)
    (W:b.1.width≤w) (C:b.2≤c) (x z:X):
    (jointRead get (directions N k).1 d b old x z).1.read=T.terminal delta raw y S x z := by
  rw [jointRead_spec _ _ G _ (directions_cover N k) _ _ _ _ _ w c V W C (O x z).1,
    Tables.terminal,square_eq xs,B]
  simp only [D,fun x z=>(O x z).2]
#print axioms tableProfile_spec
#print axioms tableBlocked_spec
#print axioms tableTerminal_spec
end KiwiLean.R412.Routing.Diagram.Search.BoardMeter
end

section
/-! ## SearchMetadataBoardGrowth -/
/-! Genuine ordinary-polynomial closure of the route bills, including the
common-route maximum over a variable number of signed directions. Inputs
are independently metered dynamic callback widths/work and static shelves. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace KiwiLean.R412.Routing.Diagram.Search.BoardMeter
open BitWork StaticMeter
variable {A:Type} {s:A→ℕ}
theorem arithmetic_growth (l w c:A→ℕ) (L:VisitGrowth s l) (W:VisitGrowth s w) (C:VisitGrowth s c) :
    VisitGrowth s (fun a=>boardWidth (l a) (w a)) ∧ VisitGrowth s (fun a=>partFee (l a) (w a) (c a)) ∧
    VisitGrowth s (fun a=>testBill (l a) (w a) (c a)) := by
  let ll:Growing s:=⟨l,L⟩;let ww:Growing s:=⟨w,W⟩;let cc:Growing s:=⟨c,C⟩
  let qu (v:Growing s):=40000*(v+2)^3
  let cmp (v:Growing s):=qu v+5*(3*v+2)+9
  let qq (v:Growing s):=(500*(v+2)^3+3)+qu (v+1)+3
  let cap:=ll*(ww+1)+(ll+ww+1)+1
  let su:=(1+ll*(cc+3))+(2+ll*(qu cap+3))+3
  exact ⟨(3*(cap+ww+1)+1+ww+1).bound,(su+cc+qq (cap+ww)+4+1).bound,(su+cc+cmp (cap+ww)+4).bound⟩
theorem board_cost_polynomial (n l k w c:A→ℕ) (N:VisitGrowth s n) (L:VisitGrowth s l)
    (K:VisitGrowth s k) (W:VisitGrowth s w) (C:VisitGrowth s c) :
    VisitGrowth s (fun a=>k a+routeFee (l a) (w a) (c a)+3) ∧
    VisitGrowth s (fun a=>blockBill (n a) (l a) (k a) (w a) (c a)) ∧
    VisitGrowth s (fun a=>jointBill (n a) (l a) (k a) (w a) (c a)) := by
  obtain ⟨p,q,r⟩:=arithmetic_growth l w c L W C
  let nn:Growing s:=⟨n,N⟩;let ll:Growing s:=⟨l,L⟩;let kk:Growing s:=⟨k,K⟩;let cc:Growing s:=⟨c,C⟩
  let wd:Growing s:=⟨_,p⟩;let part:Growing s:=⟨_,q⟩;let tst:Growing s:=⟨_,r⟩
  let cmp (v:Growing s):=40000*(v+2)^3+5*(3*v+2)+9
  let extent (sz v u:Growing s):=u+(1+sz*(u+3))+(1+sz*(cmp v+3))+4
  let v:=extent nn wd part
  exact ⟨(kk+extent ll wd part+3).bound,(nn*((kk+(ll*(tst+3)+2)+3)+3)+2).bound,
    (kk+extent ll wd (v+1)+cc+cmp wd+5).bound⟩
#print axioms arithmetic_growth
#print axioms board_cost_polynomial
end KiwiLean.R412.Routing.Diagram.Search.BoardMeter
end
