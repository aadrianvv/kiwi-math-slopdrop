import KiwiLean.R412.SearchMetadataBoardRun
import KiwiLean.R412.SearchMetadataBoundedAny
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
  let u:=vectorPrice js d b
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
