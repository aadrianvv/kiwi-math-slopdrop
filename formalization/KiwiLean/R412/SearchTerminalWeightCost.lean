import KiwiLean.R412.SearchTerminalWeights
import KiwiLean.R412.SearchTerminalCutCosts

/-! Complexity of the true diameter/band/mass scans. The diameter
maximum returns one stored value, so the pair loop cannot inflate
word width. The final selected sum uses the rational size bound. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Adaptive
variable {n a : ℕ}

def diameterBill (n W K : ℕ) := 1+n*n*(3*K+terminalCompareBill W+6)

theorem diameterScan_work (d : Fin n→Fin n→Fraction×ℕ) (point : Fin n→Bool×ℕ)
    (r : List (Fin n×Fin n)) (W K : ℕ) (hW : 3≤W)
    (wd : ∀ x y,(d x y).1.width≤W) (cd : ∀ x y,(d x y).2≤K)
    (cp : ∀ x,(point x).2≤K) :
    (diameterScan d point r).1.width≤W ∧
    (diameterScan d point r).2≤1+r.length*(3*K+terminalCompareBill W+6) := by
  induction r with
  | nil=>exact ⟨(bitsOf_width (show Within 3 1 from by norm_num [Within])).trans hW,by simp [diameterScan]⟩
  | cons p r ih=>
    obtain ⟨x,y⟩:=p
    let q:=diameterScan d point r
    have H:=leQ_work (d x y).1 q.1 (wd x y) ih.1
    have P : (maxTape (d x y).1 q.1).1.width≤W:=by
      unfold maxTape;dsimp only;split
      · exact ih.1
      · exact wd x y
    have A:=cp x
    have B:=cp y
    have C:=cd x y
    constructor
    · change (if (point x).1&&(point y).1 then (maxTape (d x y).1 q.1).1 else q.1).width≤_
      split <;> first | exact P | exact ih.1
    · change (point x).2+(point y).2+(d x y).2+q.2+(leQ (d x y).1 q.1).2+2+4≤_
      change (leQ (d x y).1 q.1).2≤terminalCompareBill W at H
      have R : q.2≤1+r.length*(3*K+terminalCompareBill W+6):=ih.2
      rw [List.length_cons,show (r.length+1)*(3*K+terminalCompareBill W+6)=r.length*(3*K+terminalCompareBill W+6)+(3*K+terminalCompareBill W+6) from Nat.succ_mul ..]
      omega

theorem terminalDiameter_work (d : Fin n→Fin n→Fraction×ℕ) (point : Fin n→Bool×ℕ)
    (W K : ℕ) (hW : 3≤W) (wd : ∀ x y,(d x y).1.width≤W)
    (cd : ∀ x y,(d x y).2≤K) (cp : ∀ x,(point x).2≤K) :
    (terminalDiameter d point).1.width≤W ∧ (terminalDiameter d point).2≤diameterBill n W K := by
  simpa only [terminalDiameter,diameterBill,List.length_product,List.length_finRange] using
    diameterScan_work d point ((List.finRange n) ×ˢ (List.finRange n)) W K hW wd cd cp

def labelBandBill (n W K : ℕ) :=
  (K+diameterBill n W K+terminalCompareBill W+3)+
  (K+qUnit W+4+diameterBill n W K+terminalCompareBill (3*W+1)+3)+2*K+n+5

theorem labelBand_work (d : Fin n→Fin n→Fraction×ℕ) (point : Fin a→Fin n→Bool×ℕ)
    (active : Fin a→Bool×ℕ) (label : Fin a→Fin n×ℕ) (width : Fraction×ℕ) (x : Fin n) (i : Fin a)
    (W K : ℕ) (hW : 3≤W) (wd : ∀ x y,(d x y).1.width≤W) (ww : width.1.width≤W)
    (cd : ∀ x y,(d x y).2≤K) (cp : ∀ i x,(point i x).2≤K) (ca : ∀ i,(active i).2≤K)
    (cr : ∀ i,(label i).2≤K) (cw : width.2≤K) :
    (labelBand d point active label width x i).2≤labelBandBill n W K := by
  let p:=terminalDiameter d (point i)
  let r:=timesPaid (bitsOf 2,1) width
  have P:=terminalDiameter_work d (point i) W K hW wd cd (cp i)
  have C : (bitsOf 2).width≤W := (bitsOf_width (show Within 3 2 from by norm_num [Within])).trans hW
  have rw : r.1.width≤3*W+1:=raw_prod_width C ww
  have rc : r.2≤K+qUnit W+4:=by
    have H:=mulQ_work (bitsOf 2) width.1 C ww
    change 1+width.2+(mulQ (bitsOf 2) width.1).2+3≤_
    omega
  have A:=leQ_work width.1 p.1 ww P.1
  have B:=leQ_work r.1 p.1 rw (P.1.trans (by omega))
  change (leQ width.1 p.1).2≤terminalCompareBill W at A
  change (leQ r.1 p.1).2≤terminalCompareBill (3*W+1) at B
  have pc : p.2≤diameterBill n W K:=P.2
  have c:=ca i
  have g:=cr i
  unfold labelBand bandDecision labelBandBill paidLE
  dsimp only
  change (width.2+p.2+(leQ width.1 p.1).2+3)+(r.2+p.2+(leQ r.1 p.1).2+3)+(active i).2+(label i).2+n+5≤_
  omega

theorem terminalWeight_work (d : Fin n→Fin n→Fraction×ℕ) (point : Fin a→Fin n→Bool×ℕ)
    (active : Fin a→Bool×ℕ) (label : Fin a→Fin n×ℕ) (width : Fraction×ℕ)
    (mass : Fin a→Fraction×ℕ) (x : Fin n) (W K s : ℕ)
    (hW : 3≤W) (wd : ∀ x y,(d x y).1.width≤W) (ww : width.1.width≤W)
    (cd : ∀ x y,(d x y).2≤K) (cp : ∀ i x,(point i x).2≤K) (ca : ∀ i,(active i).2≤K)
    (cr : ∀ i,(label i).2≤K) (cw : width.2≤K)
    (hm : ∀ i,CertifiedTape (mass i).1) (hm' : ∀ i,Short s (mass i).1.read) (cm : ∀ i,(mass i).2≤K) :
    (terminalWeight d point active label width mass x).1.width≤pathWidth s a ∧
    (terminalWeight d point active label width mass x).2≤crowdedSumBill a s K (labelBandBill n W K) :=
  crowdedSum_work mass (labelBand d point active label width x) s K _ hm hm' cm
    (fun i=>labelBand_work d point active label width x i W K hW wd ww cd cp ca cr cw)

#print axioms terminalWeight_work
end KiwiLean.R412.BitWork
