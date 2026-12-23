import KiwiLean.R412.SearchTapeStripRows
import KiwiLean.R412.SearchTapeNetBudget
import KiwiLean.R412.SearchTapeProfileBudget

/-! No chosen rail net is an input to the resource bound: select it by
walking the stored distances, and charge every labelled colour and both
the actual maximum jump and the signed aggregate. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 230000
namespace KiwiLean.R412.BitWork
open Bump.Exact Adaptive
variable {X I:Type} {n m:ℕ}

def faceProbeFee (m k:ℕ):=k+(2*m+2)+3
def facePickFee (m w k:ℕ):=k+k+faceProbeFee m k+(qUnit w+5*(3*w+2)+7)+5
def faceWidth (n r w:ℕ):=netWidth (n+1) (w+paintWidth r w)
def faceFee (n r v m w k:ℕ):=
  let p:=faceProbeFee m k;let cost:=paintCharge v r w (p+k)+k+2;let d:=w+paintWidth r w
  selectionCap n (facePickFee m w k)+k+k+
    (netFee (n+1) d cost+(noneFee (n+1) d cost+qUnit (d+noneWidth (n+1) d)+3))+6

theorem stripSelections_length (n:ℕ) (f:Fin (n+1)→Fin (n+1)→Bool×ℕ) :
    (stripSelections n f).1.length≤n+1 := by
  let l:=List.finRange (n+1);let s:=goOwners f l.reverse
  let b:=fun (i:Fin (n+1))=>anyQ (fun (j:Fin (n+1))=>near50 i j) (Fin.last n::s.1)
  change (filterWire b l).1.length≤n+1
  rw [filterWire_eq];exact (List.length_filter_le ..).trans_eq List.length_finRange

private theorem netMono {L n w k:ℕ} (h:L≤n):
    netWidth L w≤netWidth n w ∧ netFee L w k≤netFee n w k ∧
    noneFee L w k+qUnit (w+noneWidth L w)+3≤noneFee n w k+qUnit (w+noneWidth n w)+3 := by
  have W:noneWidth L w≤noneWidth n w:=by unfold noneWidth sumCap;gcongr
  have NW:netWidth L w≤netWidth n w:=by unfold netWidth;gcongr
  have N:noneFee L w k≤noneFee n w k:=by
    unfold noneFee sumVisit sumCap quotCap invBill qUnit;gcongr
  have C:cmpCap (netWidth L w)≤cmpCap (netWidth n w):=by unfold cmpCap qUnit;gcongr
  have abs:absGapFee (noneWidth L w) (noneFee L w k)≤absGapFee (noneWidth n w) (noneFee n w k):=by
    unfold absGapFee qUnit;gcongr
  refine ⟨NW,?_,?_⟩
  · unfold netFee;gcongr
  unfold qUnit;gcongr

attribute [local irreducible] CellExpr.run CellExpr.limits CellExpr.mean

theorem RailFace.numerics_fee (p:RailFace X I n m) (y:TapeRow m) (ok:y.ok) (w k:ℕ)
    (Q:Strip X n) (H:p.Reads y Q) (B:Weights I X) (mass:I→Fraction×ℕ)
    (on:I→X→Bool×ℕ) (xs:List X) (names:List I) (s ε K:Fraction)
    (N:names.Nodup) (labels:∀i,i∈names ↔ i∈B.labels) (cover:∀q,q∈xs) (ww:1≤w)
    (sw:s.width≤w) (ev:ε.valid ∧ ε.width≤w) (kv:K.valid ∧ K.width≤w)
    (C:∀i,(p.col i).2≤k) (sites:∀i,(p.site i).2≤k) (root:p.root.2≤k)
    (norm:p.norm.1.width≤w ∧ p.norm.2≤k) (Y:∀i,(y.fetch i).1.width≤w)
    (M:∀i∈names,(mass i).1.valid ∧ (mass i).1.read=B.mass i ∧ (mass i).1.width≤w ∧ (mass i).2≤k)
    (A:∀i∈names,∀x,((on i x).1=true ↔ x∈B.points i) ∧ (on i x).2≤k)
    (x z:X) :
    let d:=p.direction y mass on xs names s ε K x z
    let a:=p.directTotal y mass on xs names s ε K x
    (d.1.width≤faceWidth n names.length w ∧ d.2≤faceFee n names.length xs.length m w k) ∧
    (a.1.width≤faceWidth n names.length w ∧ a.2≤faceFee n names.length xs.length m w k) := by
  intro d a
  let pc:=faceProbeFee m k;let c:=pc+k;let r:=names.length
  have P (u:RulerIndex X I n):(p.probe y u).1.width≤w ∧ (p.probe y u).2≤pc :=
    ⟨Y _,Nat.add_le_add_right (Nat.add_le_add (C u) (fetch_work ..)) 3⟩
  let far:=p.separated y ε;let l:=stripSelections n far
  have D (i j:Fin (n+1)):(far i j).2≤facePickFee m w k := by
    let ix:RulerIndex X I n:=.inl ((p.site i).1,(p.site j).1)
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (sites i) (sites j))
      (P ix).2) (leQ_work ε (p.probe y ix).1 ev.2 (P ix).1)) 5
  have sel:l.2≤selectionCap n (facePickFee m w k):=stripSelections_fee n _ far D
  have len:l.1.length≤n+1:=stripSelections_length n far
  let v:=w+paintWidth r w;let f:=p.betaWord y mass on xs names s ε K
  let cost:=paintCharge xs.length r w c+k+2
  have F (i:Fin (n+1)) (_:i∈l.1) (t:X):(f i t).1.valid ∧ (f i t).1.width≤v ∧ (f i t).2≤cost := by
    let q:=fun g:X=>p.probe y (.inr (i,.inl g));let b:=colourWire mass on q xs p.root.1 names s ε K t
    have inM (g) (hg:g∈names):=(M g hg).2.2.2.trans (show k≤c by dsimp only [c];omega)
    have V:=colourWire_fee B mass on q (Q.value i) xs p.root.1 names s ε K t w c ww sw ev kv N labels cover
      (fun j hj=>⟨(M j hj).1,(M j hj).2.1,(M j hj).2.2.1,inM j hj⟩)
      (fun j hj t=>⟨(A j hj t).1,(A j hj t).2.trans (Nat.le_add_left ..)⟩)
      (fun t=>let u:RulerIndex X I n:=.inr (i,.inl t)
              ⟨(ok (p.col u).1).1,H.value i t,(P u).1,(P u).2.trans (Nat.le_add_right ..)⟩)
    have valid:=(p.betaWord_read y Q H ok B mass on xs names s ε K ev.1 kv.1 N labels cover
      (fun j hj=>⟨(M j hj).1,(M j hj).2.1⟩) (fun j hj t=>(A j hj t).1) i t).1.1
    exact ⟨valid,V.1.trans (Nat.le_add_left ..),Nat.add_le_add_right (Nat.add_le_add V.2 root) 2⟩
  have NW:p.norm.1.width≤v:=norm.1.trans (Nat.le_add_right ..)
  have DC:=netPeak_fee f l.1 p.norm.1 p.root.1 x z v cost NW F
  have AC:=netTotal_fee f l.1 p.norm.1 p.root.1 x v cost NW F
  obtain ⟨wide,dc,ac⟩:=netMono (w:=v) (k:=cost) len
  have prep:=Nat.add_le_add (Nat.add_le_add sel norm.2) root
  exact ⟨⟨DC.1.trans wide,Nat.add_le_add_right (Nat.add_le_add prep (DC.2.trans (dc.trans (Nat.le_add_right ..)))) 6⟩,
    AC.1.trans wide,Nat.add_le_add_right (Nat.add_le_add prep (AC.2.trans (ac.trans (Nat.le_add_left ..)))) 6⟩

#print axioms stripSelections_length
#print axioms RailFace.numerics_fee
end KiwiLean.R412.BitWork
