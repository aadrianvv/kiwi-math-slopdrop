import KiwiLean.R412.SearchTerminalSignalCost
import KiwiLean.R412.SearchTerminalSharingCost

/-! Cost of actual candidate selection includes both the full
ownership predicate and the exact local-coordinate/port test; no
need to assume the candidate eventually succeeds. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Adaptive
variable {e v f j : ℕ}

def portBill (e W K : ℕ) :=
  (1+e*(K+3))+K+stageK W K 2+K+2*terminalCompareBill (stageW W 2)+4+4

theorem terminalPort_work (port : Fin e→Bool×ℕ) (base : Fin e) (reverse : Bool×ℕ)
    (point shift nominal : Fraction×ℕ) (W K : ℕ) (hW : 3≤W)
    (hr : reverse.2≤K) (hp : StageBound W K 0 point) (hs : StageBound W K 0 shift)
    (hn : StageBound W K 0 nominal) (hc : ∀ i,(port i).2≤K) :
    (terminalPort port base reverse point shift nominal).2≤portBill e W K := by
  let G:=terminalGlobal reverse point shift
  have B:=terminalGlobal_bound reverse point shift W K hW hr hp hs
  have Q:=bound_promote (bound_promote hn)
  have L : G.1.width≤stageW W 2:=B.1
  have L' : nominal.1.width≤stageW W 2:=Q.1
  have C:=leQ_work G.1 nominal.1 L L'
  have D:=leQ_work nominal.1 G.1 L' L
  have H := (finiteQ_charge port (List.finRange e) K (fun i _=>hc i)).2.1
  rw [List.length_finRange] at H
  have J:=hc base
  have gc : G.2≤stageK W K 2:=B.2
  have nc : nominal.2≤K:=hn.2
  change (leQ G.1 nominal.1).2≤terminalCompareBill (stageW W 2) at C
  change (leQ nominal.1 G.1).2≤terminalCompareBill (stageW W 2) at D
  change (anyQ port (List.finRange e)).2+(port base).2+(G.2+nominal.2+(leQ G.1 nominal.1).2+(leQ nominal.1 G.1).2+4)+4≤_
  unfold portBill;omega

def candidateBill (_v f j e s K W L : ℕ) :=
  let U:=max (stageW (CutTape.baseW f s) 7) W+3
  let T:=max (stageK (CutTape.baseW f s) (CutTape.baseK f s K) 7) L
  L+CutTape.ownsBill f j s K+stageK (CutTape.baseW f s) (CutTape.baseK f s K) 7+
  portBill e U T+5

theorem terminalCandidate_work (Q : CutTape v f j) (z : Fin f→Fraction×ℕ) (tag : Bool×ℕ)
    (port : Fin e→Bool×ℕ) (base : Fin e) (reverse : Bool×ℕ) (shift nominal : Fraction×ℕ)
    (s K W L : ℕ)
    (hc : ∀ i,CertifiedTape (Q.cost i).1) (hs : ∀ i,Short s (Q.cost i).1.read)
    (cc : ∀ i,(Q.cost i).2≤K) (cs : ∀ i x,(Q.side i x).2≤K)
    (hz : ∀ i,CertifiedTape (z i).1) (hshort : ∀ i,Short s (z i).1.read) (cz : ∀ i,(z i).2≤K)
    (ct : tag.2≤L) (cr : reverse.2≤L) (cp : ∀ i,(port i).2≤L)
    (sh : shift.1.width≤W) (ch : shift.2≤L) (sn : nominal.1.width≤W) (cn : nominal.2≤L) :
    (terminalCandidate Q z tag port base reverse shift nominal).2≤candidateBill v f j e s K W L := by
  let p:=Q.point z (Q.u Q.focus)
  let U:=max (stageW (CutTape.baseW f s) 7) W+3
  let T:=max (stageK (CutTape.baseW f s) (CutTape.baseK f s K) 7) L
  have P:=Q.point_cost s K hc hs cc cs z hz hshort cz (Q.u Q.focus)
  have O:=Q.owns_cost s K hc hs cc cs z hz hshort cz
  have U1 : stageW (CutTape.baseW f s) 7≤U:=by
    unfold U
    exact (le_max_left ..).trans (Nat.le_add_right ..)
  have U2 : W≤U:=by
    unfold U
    exact (le_max_right ..).trans (Nat.le_add_right ..)
  have T1 : stageK (CutTape.baseW f s) (CutTape.baseK f s K) 7≤T:=le_max_left ..
  have T2 : L≤T:=le_max_right ..
  have pp : StageBound U T 0 p:=⟨P.1.trans U1,P.2.trans T1⟩
  have ph : StageBound U T 0 shift:=⟨sh.trans U2,ch.trans T2⟩
  have pn : StageBound U T 0 nominal:=⟨sn.trans U2,cn.trans T2⟩
  have B:=terminalPort_work port base reverse p shift nominal U T (by unfold U;omega)
    (cr.trans (le_max_right ..)) pp ph pn (fun i=>(cp i).trans (le_max_right ..))
  change tag.2+(Q.owns z).2+p.2+(terminalPort port base reverse p shift nominal).2+5≤_
  have pc:=P.2
  have pc' : p.2≤stageK (CutTape.baseW f s) (CutTape.baseK f s K) 7:=pc
  change tag.2+(Q.owns z).2+p.2+(terminalPort port base reverse p shift nominal).2+5≤L+CutTape.ownsBill f j s K+stageK (CutTape.baseW f s) (CutTape.baseK f s K) 7+portBill e U T+5
  clear pc
  omega

#print axioms terminalCandidate_work
end KiwiLean.R412.BitWork
