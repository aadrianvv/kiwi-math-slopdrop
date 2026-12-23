import KiwiLean.R412.SearchTerminalBalls
import KiwiLean.R412.GuardBudget

/-! Literal finite preflight: all dimensions, edge prices, weight ranges,
scaled diameters and actual ball sums are scanned, including failing
reports. The bound will be obtained from the primitive word operations,
not an assumed unit-cost Rat decision. -/
set_option autoImplicit false
set_option maxHeartbeats 180000
namespace KiwiLean.R412.BitWork
open scoped Classical
open Adaptive

variable {n a : ℕ}

def andBill (p q : Bool×ℕ) : Bool×ℕ := (p.1&&q.1,p.2+q.2+2)
def notBill (p : Bool×ℕ) : Bool×ℕ := (!p.1,p.2+1)
def paidLE (p q : Fraction×ℕ) : Bool×ℕ :=
  let t:=leQ p.1 q.1
  (t.1,p.2+q.2+t.2+3)
def paidMul (p q : Fraction×ℕ) : Fraction×ℕ :=
  let t:=mulQ p.1 q.1
  (t.1,p.2+q.2+t.2+3)

def terminalPermit (d : Fin n→Fin n→Fraction×ℕ) (w : Fin a→Fin n→Fraction×ℕ)
    (width : Fin a→Fraction×ℕ) (edges : Fin a→ℕ)
    (price : (i:Fin a)→Fin (edges i)→Fraction×ℕ)
    (C B powL M k : Fraction) : Bool×ℕ :=
  let z : Fraction×ℕ := (zeroTape,1)
  let o : Fraction×ℕ := (bitsOf 1,1)
  let c : Fraction×ℕ := (C,1)
  let b : Fraction×ℕ := (B,1)
  let u := paidMul (paidMul (paidMul (bitsOf 24,1) (M,1)) c) (k,1)
  let verts:=List.finRange n
  let names:=List.finRange a
  let global:=andBill (paidLE o c) (notBill (paidLE b z))
  let diag:=everyQ (fun x=>everyQ (fun y=>paidLE (d x y) (powL,1)) verts) verts
  let row (i : Fin a) :=
    let r:=width i
    let sh:=paidMul u r
    let v₀:=paidLE o r
    let v₁:=everyQ (fun f=>paidLE z (price i f)) (List.finRange (edges i))
    let v₂:=everyQ (fun x=>let p:=w i x;andBill (paidLE z p) (paidLE p b)) verts
    let v₃:=everyQ (fun x=>everyQ (fun y=>paidLE (d x y) (sh.1,1)) verts) verts
    let v₄:=terminalVerifyBalls d (w i) r.1 B
    let v:=andBill v₀ (andBill v₁ (andBill v₂ (andBill v₃ v₄)))
    (v.1,v.2+sh.2+3)
  let all:=andBill global (andBill diag (everyQ row names))
  (all.1,all.2+u.2+5)

@[simp] theorem andBill_true (p q : Bool×ℕ) : (andBill p q).1=true ↔ p.1=true ∧ q.1=true := by simp [andBill]
@[simp] theorem notBill_true (p : Bool×ℕ) : (notBill p).1=true ↔ p.1=false := by simp [notBill]
theorem paidLE_read {p q : Fraction×ℕ} (hp : p.1.valid) (hq : q.1.valid) :
    (paidLE p q).1=true ↔ p.1.read≤q.1.read := leQ_read hp hq
theorem paidMul_read (p q : Fraction×ℕ) : (paidMul p q).1.read=p.1.read*q.1.read := mulQ_read _ _
theorem paidMul_cert (p q : Fraction×ℕ) : CertifiedTape (paidMul p q).1 := certified_product _ _

/-- The measured preflight is precisely the predicate that the manuscript's
actual guard checks. Enumerate shape-dependent edge slots independently for
each name; the later adapter uses the static chart ordering. -/
theorem terminalPermit_read (d : Fin n→Fin n→Fraction×ℕ) (w : Fin a→Fin n→Fraction×ℕ)
    (width : Fin a→Fraction×ℕ) (edges : Fin a→ℕ)
    (price : (i:Fin a)→Fin (edges i)→Fraction×ℕ)
    (C B powL M k : Fraction)
    (hd : ∀ x y,CertifiedTape (d x y).1) (hw : ∀ i x,CertifiedTape (w i x).1)
    (hr : ∀ i,CertifiedTape (width i).1) (hp : ∀ i f,CertifiedTape (price i f).1)
    (hC : CertifiedTape C) (hB : CertifiedTape B) (hL : CertifiedTape powL)
    (_hM : CertifiedTape M) (_hk : CertifiedTape k) :
    (terminalPermit d w width edges price C B powL M k).1=true ↔
    1≤C.read ∧ 0<B.read ∧ (∀ x y,(d x y).1.read≤powL.read) ∧
    ∀ i,1≤(width i).1.read ∧ (∀ f,0≤(price i f).1.read) ∧
      (∀ x,0≤(w i x).1.read ∧ (w i x).1.read≤B.read) ∧
      (∀ x y,(d x y).1.read≤24*(M.read*C.read)*k.read*(width i).1.read) ∧
      Perturbation.Exact.verifyBalls (fun x y=>(d x y).1.read) (fun x=>(w i x).1.read) (width i).1.read B.read=true := by
  have hz : zeroTape.valid:=zeroTape_ok.2.1
  have ho : (bitsOf 1).valid:=bitsOf_valid 1
  have h24 : (bitsOf 24).valid:=bitsOf_valid 24
  have ucert := paidMul_cert (paidMul (paidMul (bitsOf 24,1) (M,1)) (C,1)) (k,1)
  unfold terminalPermit
  simp only [andBill_true,notBill_true,everyQ_true,List.mem_finRange,true_implies]
  rw [paidLE_read ho hC.1,show (paidLE (B,1) (zeroTape,1)).1=false ↔ ¬B.read≤zeroTape.read by
    constructor
    · intro h hp
      have H := (paidLE_read (p:=(B,1)) (q:=(zeroTape,1)) hB.1 hz).mpr hp
      simp [h] at H
    · intro h
      cases E:(paidLE (B,1) (zeroTape,1)).1 with
      | false=>rfl
      | true=>exact False.elim (h ((paidLE_read (p:=(B,1)) (q:=(zeroTape,1)) hB.1 hz).mp E))]
  simp only [bitsOf_read,zeroTape_ok.1,not_le,and_assoc]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr (forall_congr' fun x=>forall_congr' fun y=>paidLE_read (hd x y).1 hL.1)
  apply forall_congr' fun i=>?_
  rw [paidLE_read ho (hr i).1]
  simp only [bitsOf_read]
  apply and_congr Iff.rfl
  apply and_congr (forall_congr' fun f=>paidLE_read hz (hp i f).1)
  apply and_congr (forall_congr' fun x=>and_congr (paidLE_read hz (hw i x).1) (paidLE_read (hw i x).1 hB.1))
  apply and_congr _ (by rw [terminalVerifyBalls_read d (w i) hd (hw i) (hr i) hB])
  refine forall_congr' fun x=>forall_congr' fun y=>?_ 
  let sh:=paidMul (paidMul (paidMul (paidMul (bitsOf 24,1) (M,1)) (C,1)) (k,1)) (width i)
  have hs : CertifiedTape sh.1 := paidMul_cert ..
  change (paidLE (d x y) (sh.1,1)).1=true ↔ _
  rw [paidLE_read (p:=d x y) (q:=(sh.1,1)) (hd x y).1 hs.1]
  dsimp only [sh]
  simp only [paidMul_read,bitsOf_read]
  ring_nf

/-- The measured operations can be composed by polynomial upper bounds. -/
theorem paidLE_work (p q : Fraction×ℕ) (W : ℕ) (hp : p.1.width≤W) (hq : q.1.width≤W) :
    (paidLE p q).2≤p.2+q.2+terminalCompareBill W+3 := by
  have H:=leQ_work p.1 q.1 hp hq
  change p.2+q.2+(leQ p.1 q.1).2+3≤_
  unfold terminalCompareBill;omega

theorem paidMul_limits (p q : Fraction×ℕ) (W : ℕ) (hp : p.1.width≤W) (hq : q.1.width≤W) :
    (paidMul p q).1.width≤3*W+1 ∧ (paidMul p q).2≤p.2+q.2+qUnit W+3 := by
  exact ⟨raw_prod_width hp hq,Nat.add_le_add_right (Nat.add_le_add_left (mulQ_work _ _ hp hq) _) _⟩

/-- No runtime premise on a particular candidate's acceptance. This
quantity is an explicit function of input accessor costs, longest word,
number of source vertices and test names, and a bound on the number of
actual finite cut slots, rather than the numeric LP values. -/
def terminalPermitBill (n a e s W K : ℕ) :=
  let U:=100*(W+1)
  let J:=K+terminalCompareBill U+10
  let T:=1+n*(J+3)
  let H:=3*qUnit U+15
  let G:=2*J+1+n*(T+3)+8
  let R:=J+(1+e*(J+3))+(1+n*(2*J+5))+(1+n*(T+3))+
    (1+n*((1+n*(terminalJudgeBill n s W K+3))+3))+H+K+qUnit U+30
  H+G+(1+a*(R+3))+20


theorem terminalPermit_work (d : Fin n→Fin n→Fraction×ℕ) (w : Fin a→Fin n→Fraction×ℕ)
    (width : Fin a→Fraction×ℕ) (edges : Fin a→ℕ)
    (price : (i:Fin a)→Fin (edges i)→Fraction×ℕ)
    (C B powL M k : Fraction) (e s W K : ℕ) (hW : 6≤W)
    (hd : ∀ x y,CertifiedTape (d x y).1) (hw : ∀ i x,CertifiedTape (w i x).1)
    (hr : ∀ i,CertifiedTape (width i).1) (_hp : ∀ i f,CertifiedTape (price i f).1)
    (_hC : CertifiedTape C) (hB : CertifiedTape B) (_hL : CertifiedTape powL)
    (_hM : CertifiedTape M) (_hk : CertifiedTape k) (hs : ∀ i x,Short s (w i x).1.read)
    (wd : ∀ x y,(d x y).1.width≤W) (ww : ∀ i x,(w i x).1.width≤W)
    (wr : ∀ i,(width i).1.width≤W) (wp : ∀ i f,(price i f).1.width≤W)
    (wC : C.width≤W) (wB : B.width≤W) (wL : powL.width≤W) (wM : M.width≤W) (wk : k.width≤W)
    (cd : ∀ x y,(d x y).2≤K) (cw : ∀ i x,(w i x).2≤K)
    (cr : ∀ i,(width i).2≤K) (cp : ∀ i f,(price i f).2≤K) (he : ∀ i,edges i≤e) :
    (terminalPermit d w width edges price C B powL M k).2≤terminalPermitBill n a e s W K := by
  let U:=100*(W+1)
  let J:=K+terminalCompareBill U+10
  let T:=1+n*(J+3)
  let H:=3*qUnit U+15
  let R:=J+(1+e*(J+3))+(1+n*(2*J+5))+(1+n*(T+3))+
    (1+n*((1+n*(terminalJudgeBill n s W K+3))+3))+H+K+qUnit U+30
  let z : Fraction×ℕ := (zeroTape,1)
  let o : Fraction×ℕ := (bitsOf 1,1)
  let c : Fraction×ℕ := (C,1)
  let b : Fraction×ℕ := (B,1)
  let p:=paidMul (bitsOf 24,1) (M,1)
  let q:=paidMul p c
  let u:=paidMul q (k,1)
  have WU : W≤U := by dsimp [U];omega
  have wz : z.1.width≤W := by change zeroTape.width≤W;rw [zeroTape_ok.2.2];omega
  have wo : o.1.width≤W := by exact (bitsOf_width (show Within 6 1 by norm_num [Within])).trans hW
  have w24 : (bitsOf 24).width≤W := (bitsOf_width (show Within 6 24 by norm_num [Within])).trans hW
  have P:=paidMul_limits (bitsOf 24,1) (M,1) W w24 wM
  have wp' : p.1.width≤3*W+1 := P.1
  have Q:=paidMul_limits p c (3*W+1) wp' (wC.trans (by omega))
  have wq : q.1.width≤9*W+4 := Q.1.trans_eq (by ring)
  have A:=paidMul_limits q (k,1) (9*W+4) wq (wk.trans (by omega))
  have wu : u.1.width≤27*W+13 := A.1.trans_eq (by ring)
  have monotoneUnit {x y : ℕ} (h : x≤y) : qUnit x≤qUnit y := by unfold qUnit;gcongr
  have pc := (paidMul_limits (bitsOf 24,1) (M,1) U (w24.trans WU) (wM.trans WU)).2
  have qc := (paidMul_limits p c U (wp'.trans (by dsimp [U];omega)) (wC.trans WU)).2
  have uc := (paidMul_limits q (k,1) U (wq.trans (by dsimp [U];omega)) (wk.trans WU)).2
  have hU : u.2≤H := by
    change p.2≤1+1+qUnit U+3 at pc
    change q.2≤p.2+1+qUnit U+3 at qc
    change u.2≤q.2+1+qUnit U+3 at uc
    dsimp [H];omega
  have pairBound (x y : Fraction×ℕ) (hx : x.1.width≤U) (hy : y.1.width≤U)
      (cx : x.2≤K+1) (cy : y.2≤1) : (paidLE x y).2≤J := by
    have E:=paidLE_work x y U hx hy
    dsimp [J];omega
  have pairBound' (x y : Fraction×ℕ) (hx : x.1.width≤U) (hy : y.1.width≤U)
      (cx : x.2≤1) (cy : y.2≤K+1) : (paidLE x y).2≤J := by
    have E:=paidLE_work x y U hx hy
    dsimp [J];omega
  have g₁:=pairBound o c (wo.trans WU) (wC.trans WU) (by change 1≤K+1;omega) (by rfl)
  have g₂:=pairBound b z (wB.trans WU) (wz.trans WU) (by change 1≤K+1;omega) (by rfl)
  let verts:=List.finRange n
  let names:=List.finRange a
  let diag:=everyQ (fun x=>everyQ (fun y=>paidLE (d x y) (powL,1)) verts) verts
  have diagRow (x : Fin n) : (everyQ (fun y=>paidLE (d x y) (powL,1)) verts).2≤T := by
    have h:=(finiteQ_charge _ verts J (fun y _=>pairBound (d x y) (powL,1) ((wd x y).trans WU) (wL.trans WU) ((cd x y).trans (by omega)) le_rfl)).1
    simpa [verts,T] using h
  have diagCost : diag.2≤1+n*(T+3) := by
    simpa [diag,verts] using (finiteQ_charge _ verts T (fun x _=>diagRow x)).1
  let row (i : Fin a) :=
    let r:=width i
    let sh:=paidMul u r
    let v₀:=paidLE o r
    let v₁:=everyQ (fun f=>paidLE z (price i f)) (List.finRange (edges i))
    let v₂:=everyQ (fun x=>let p:=w i x;andBill (paidLE z p) (paidLE p b)) verts
    let v₃:=everyQ (fun x=>everyQ (fun y=>paidLE (d x y) (sh.1,1)) verts) verts
    let v₄:=terminalVerifyBalls d (w i) r.1 B
    let v:=andBill v₀ (andBill v₁ (andBill v₂ (andBill v₃ v₄)))
    (v.1,v.2+sh.2+3)
  have rows (i : Fin a) : (row i).2≤R := by
    let r:=width i
    let sh:=paidMul u r
    have L:=paidMul_limits u r (27*W+13) wu ((wr i).trans (by omega))
    have wsh : sh.1.width≤U := L.1.trans (by dsimp [U];omega)
    have csh := (paidMul_limits u r U (wu.trans (by dsimp [U];omega)) ((wr i).trans WU)).2
    have c₀ := pairBound' o r (wo.trans WU) ((wr i).trans WU) (by rfl) ((cr i).trans (by omega))
    have c₁ := (finiteQ_charge _ (List.finRange (edges i)) J
      (fun f _=>pairBound' z (price i f) (wz.trans WU) ((wp i f).trans WU) (by rfl) ((cp i f).trans (by omega)))).1
    rw [List.length_finRange] at c₁
    have c₁' := c₁.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (he i)) 1)
    have bb (x : Fin n) := pairBound' z (w i x) (wz.trans WU) ((ww i x).trans WU) (by rfl) ((cw i x).trans (by omega))
    have bt (x : Fin n) := pairBound (w i x) b ((ww i x).trans WU) (wB.trans WU) ((cw i x).trans (by omega)) (by rfl)
    have b₂ (x : Fin n) : (andBill (paidLE z (w i x)) (paidLE (w i x) b)).2≤2*J+2 := by
      change (paidLE z (w i x)).2+(paidLE (w i x) b).2+2≤_
      have hb₁:=bb x;have hb₂:=bt x;omega
    have c₂ := (finiteQ_charge _ verts (2*J+2) (fun x _=>b₂ x)).1
    have h₃ (x : Fin n) : (everyQ (fun y=>paidLE (d x y) (sh.1,1)) verts).2≤T := by
      have E := (finiteQ_charge _ verts J (fun y _=>pairBound (d x y) (sh.1,1) ((wd x y).trans WU) wsh ((cd x y).trans (by omega)) le_rfl)).1
      simpa [verts,T] using E
    have c₃ := (finiteQ_charge _ verts T (fun x _=>h₃ x)).1
    have c₄ := terminalVerifyBalls_work d (w i) r.1 B s W K hd (hw i) (hr i) hB (hs i) wd (wr i) wB cd (cw i)
    change sh.2≤_ at csh
    have rc : r.2≤K:=cr i
    change (paidLE o (width i)).2≤J at c₀
    have E₂ : (everyQ (fun x=>andBill (paidLE z (w i x)) (paidLE (w i x) b)) verts).2≤1+n*(2*J+5) := by
      simpa only [verts,List.length_finRange,show 2*J+2+3=2*J+5 by omega] using c₂
    have E₃ : (everyQ (fun x=>everyQ (fun y=>paidLE (d x y) ((paidMul u (width i)).1,1)) verts) verts).2≤1+n*(T+3) := by
      simpa only [verts,List.length_finRange] using c₃
    change (terminalVerifyBalls d (w i) (width i).1 B).2≤1+n*((1+n*(terminalJudgeBill n s W K+3))+3) at c₄
    change (paidMul u (width i)).2≤u.2+(width i).2+qUnit U+3 at csh
    simp only [row,andBill]
    dsimp only [R]
    have rCost:=cr i
    simp only [andBill] at E₂
    omega
  have allRows := (finiteQ_charge row names R (fun i _=>rows i)).1
  change (andBill (andBill (paidLE o c) (notBill (paidLE b z))) (andBill diag (everyQ row names))).2+u.2+5≤_
  simp only [andBill,notBill] at *
  rw [show names.length=a by simp [names]] at allRows
  dsimp only [terminalPermitBill]
  change _ ≤ H+(2*J+1+n*(T+3)+8)+(1+a*(R+3))+20
  omega


#print axioms terminalPermit_read
end KiwiLean.R412.BitWork
