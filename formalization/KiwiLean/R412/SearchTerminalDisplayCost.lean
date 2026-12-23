import KiwiLean.R412.SearchTerminalDisplay
import KiwiLean.R412.SearchTerminalCandidateCost

/-! A true binary width and cost bound for the displayed coordinate;
an absent name and a junction take their original separate branches. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Adaptive
variable {e a v f j : ℕ}

theorem terminalCandidate_width (Q : CutTape v f j) (z : Fin f→Fraction×ℕ) (tag : Bool×ℕ)
    (port : Fin e→Bool×ℕ) (base : Fin e) (reverse : Bool×ℕ) (shift nominal : Fraction×ℕ)
    (s K : ℕ) (hc : ∀ i,CertifiedTape (Q.cost i).1) (hs : ∀ i,Short s (Q.cost i).1.read)
    (cc : ∀ i,(Q.cost i).2≤K) (cs : ∀ i x,(Q.side i x).2≤K)
    (hz : ∀ i,CertifiedTape (z i).1) (hshort : ∀ i,Short s (z i).1.read) (cz : ∀ i,(z i).2≤K)
    (q : Fraction) (h : (terminalCandidate Q z tag port base reverse shift nominal).1=some q) :
    q.width≤stageW (CutTape.baseW f s) 7 := by
  have P:=(Q.point_cost s K hc hs cc cs z hz hshort cz (Q.u Q.focus)).1
  unfold terminalCandidate at h
  dsimp only at h
  split at h
  · obtain rfl:=Option.some.inj h
    exact P
  · contradiction

theorem terminalLocate_width (cand : Fin a→Option Fraction×ℕ) (W : ℕ)
    (hc : ∀ i q,(cand i).1=some q→q.width≤W) (r : List (Fin a))
    (i : Fin a) (q : Fraction) (h : (terminalLocate cand r).1=some (i,q)) : q.width≤W := by
  induction r with
  | nil=>contradiction
  | cons j r ih=>
    rw [terminalLocate] at h
    cases H:(cand j).1 with
    | none=>exact ih (by simpa only [H] using h)
    | some p=>
      simp only [H,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩:=h
      exact hc j p H

def displayBill (e W K L : ℕ) := 1+e*(K+3)+L+2*K+stageK W K 2+e+5

theorem terminalDisplayRow_work (port : Fin e→Bool×ℕ) (loc : Option (Fin a×Fraction)×ℕ)
    (base : Fin a→Fin e) (reverse : Fin a→Bool×ℕ) (shift : Fin a→Fraction×ℕ)
    (nominal : Fin e→Fraction×ℕ) (i : Fin e) (W K L : ℕ)
    (hW : 3≤W) (hK : 1≤K)
    (hp : ∀ j,(port j).2≤K) (hr : ∀ j,(reverse j).2≤K)
    (hs : ∀ j,(shift j).1.width≤W∧(shift j).2≤K)
    (hn : ∀ i,(nominal i).1.width≤W∧(nominal i).2≤K)
    (hl : ∀ j q,loc.1=some (j,q)→q.width≤W) (cl : loc.2≤L) :
    (terminalDisplayRow port loc base reverse shift nominal i).1.2.width≤stageW W 2 ∧
    (terminalDisplayRow port loc base reverse shift nominal i).2≤displayBill e W K L := by
  have P:=(finiteQ_charge port (List.finRange e) K (fun j _=>hp j)).2.1
  rw [List.length_finRange] at P
  unfold terminalDisplayRow
  dsimp only
  split
  · have H:=hn i
    have H' := hp i
    have H0 : StageBound W K 0 (nominal i):=H
    have H2:=bound_promote (bound_promote H0)
    refine ⟨H2.1,?_⟩
    unfold displayBill;omega
  · cases h:loc.1 with
    | none=>
      have B : zeroTape.width≤3:=by decide
      have W' : 3≤stageW W 2:=by rw [stageW_succ,stageW_succ];unfold growW;omega
      exact ⟨B.trans W',by dsimp only;unfold displayBill;omega⟩
    | some p=>
      obtain ⟨j,q⟩:=p
      have H:=terminalGlobal_bound (reverse j) (q,1) (shift j) W K hW (hr j) ⟨hl j q h,hK⟩ (hs j)
      exact ⟨H.1,by have B:=H.2;dsimp only;unfold displayBill;omega⟩

#print axioms terminalLocate_width
#print axioms terminalDisplayRow_work
end KiwiLean.R412.BitWork
