import KiwiLean.R412.SearchTerminalSharing
import KiwiLean.R412.SearchTerminalCutCosts

/-! Real finite two-endpoint sharing work. Ownership tests use the
full all-pairs scans; the equality test is of the actual binary floor
integers with a word width bound, even for negative coordinates. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Adaptive
namespace CutTape
variable {v f j : ℕ} (Q : CutTape v f j)

def slotWidth (f s W : ℕ) := 3*max (stageW (baseW f s) 7) (W+1)+3

theorem slot_width (s K : ℕ) (hc : ∀ i,CertifiedTape (Q.cost i).1)
    (hs : ∀ i,Short s (Q.cost i).1.read) (cc : ∀ i,(Q.cost i).2≤K)
    (cs : ∀ i x,(Q.side i x).2≤K) (z : Fin f→Fraction×ℕ)
    (hz : ∀ i,CertifiedTape (z i).1) (hshort : ∀ i,Short s (z i).1.read)
    (cz : ∀ i,(z i).2≤K) (r : Fraction×ℕ) (W : ℕ) (wr : r.1.width≤W) :
    (Q.slot z r).1.word.length≤slotWidth f s W := by
  let U:=max (stageW (baseW f s) 7) (W+1)
  let a:=Q.point z (Q.u Q.focus)
  let b:=invQ r.1
  have A:=(Q.point_cost s K hc hs cc cs z hz hshort cz (Q.u Q.focus)).1
  have aw : a.1.width≤U:=A.trans (le_max_left ..)
  have bw : b.1.width≤U:=(inv_limits r.1 wr).1.trans (le_max_right ..)
  have C:=raw_prod_width aw bw
  have H:=(floorQ_limits (mulQ a.1 b.1).1 C).1
  exact H

end CutTape

def signedEqual_bill (W K : ℕ) := 2*K+2*terminalCompareBill (W+1)+4

theorem signedEqual_work (a b : Signed×ℕ) (W K : ℕ) (ha : a.1.word.length≤W)
    (hb : b.1.word.length≤W) (ca : a.2≤K) (cb : b.2≤K) :
    (signedEqual a b).2≤signedEqual_bill W K := by
  have A : (signedRat a.1).width≤W+1:=max_le (ha.trans (Nat.le_succ W)) (by change 1≤W+1;omega)
  have B : (signedRat b.1).width≤W+1:=max_le (hb.trans (Nat.le_succ W)) (by change 1≤W+1;omega)
  have C:=leQ_work (signedRat a.1) (signedRat b.1) A B
  have D:=leQ_work (signedRat b.1) (signedRat a.1) B A
  change (leQ (signedRat a.1) (signedRat b.1)).2≤terminalCompareBill (W+1) at C
  change (leQ (signedRat b.1) (signedRat a.1)).2≤terminalCompareBill (W+1) at D
  change a.2+b.2+(leQ (signedRat a.1) (signedRat b.1)).2+(leQ (signedRat b.1) (signedRat a.1)).2+4≤_
  unfold signedEqual_bill;omega

def terminalShareBill (f j s K W L T : ℕ) :=
  2*(T+CutTape.ownsBill f j s K+3)+
  signedEqual_bill (CutTape.slotWidth f s W) (CutTape.slotBill f s K W L)+4

theorem terminalSharing_work {v f j n : ℕ} (Q : CutTape v f j) (z : Fin n→Fin f→Fraction×ℕ)
    (shield : Fin n→Bool×ℕ) (r : Fraction×ℕ) (x y : Fin n) (s K W L T : ℕ)
    (hc : ∀ i,CertifiedTape (Q.cost i).1) (hs : ∀ i,Short s (Q.cost i).1.read)
    (cc : ∀ i,(Q.cost i).2≤K) (cs : ∀ i x,(Q.side i x).2≤K)
    (hz : ∀ x i,CertifiedTape (z x i).1) (hshort : ∀ x i,Short s (z x i).1.read)
    (cz : ∀ x i,(z x i).2≤K)
    (wr : r.1.width≤W) (cr : r.2≤L) (ht : ∀ x,(shield x).2≤T) :
    (terminalSharing Q z shield r x y).2≤terminalShareBill f j s K W L T := by
  have X:=Q.owns_cost s K hc hs cc cs (z x) (hz x) (hshort x) (cz x)
  have Y:=Q.owns_cost s K hc hs cc cs (z y) (hz y) (hshort y) (cz y)
  have SX:=Q.slot_width s K hc hs cc cs (z x) (hz x) (hshort x) (cz x) r W wr
  have SY:=Q.slot_width s K hc hs cc cs (z y) (hz y) (hshort y) (cz y) r W wr
  have CX:=Q.slot_cost s K hc hs cc cs (z x) (hz x) (hshort x) (cz x) r W L wr cr
  have CY:=Q.slot_cost s K hc hs cc cs (z y) (hz y) (hshort y) (cz y) r W L wr cr
  have S:=signedEqual_work (Q.slot (z x) r) (Q.slot (z y) r) _ _ SX SY CX CY
  have A:=ht x;have B:=ht y
  unfold terminalSharing terminalEligible terminalShareBill
  dsimp only
  omega

#print axioms terminalSharing_work
end KiwiLean.R412.BitWork
