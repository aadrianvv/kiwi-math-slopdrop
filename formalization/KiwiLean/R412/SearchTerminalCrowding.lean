import KiwiLean.R412.SearchTerminalBalls
import KiwiLean.R412.RationalBuckets

/-! Measured bucket accumulation over the real sharing relation. The generic
Boolean accessor is a charged input wire, not a purported complete algorithm:
its exact shield/ownership/grid realization is proved independently. -/
set_option autoImplicit false
set_option maxHeartbeats 160000
namespace KiwiLean.R412.BitWork
open Adaptive
open scoped Classical
variable {n a : ℕ}

def crowdedCell (w : Fin n→Fraction×ℕ) (sh : Fin n→Bool×ℕ) (x : Fin n) : Fraction×ℕ :=
  let p:=w x
  let q:=sh x
  (if q.1 then p.1 else zeroTape,p.2+q.2+3)

theorem crowdedCell_spec (w : Fin n→Fraction×ℕ) (sh : Fin n→Bool×ℕ) (x : Fin n)
    (hw : CertifiedTape (w x).1) : CertifiedTape (crowdedCell w sh x).1 ∧
      (crowdedCell w sh x).1.read=if (sh x).1 then (w x).1.read else 0 := by
  unfold crowdedCell; dsimp only
  split
  · exact ⟨hw,rfl⟩
  · exact ⟨show CertifiedTape zeroTape from certified_bits 0,zeroTape_ok.1⟩

def crowdedSum (w : Fin n→Fraction×ℕ) (sh : Fin n→Bool×ℕ) : Fraction×ℕ :=
  let r:=tabulate (crowdedCell w sh)
  let a:=pathTotal r.1 (List.finRange n)
  (a.1,r.2+a.2+3)

theorem crowdedSum_spec (w : Fin n→Fraction×ℕ) (sh : Fin n→Bool×ℕ)
    (hw : ∀ x,CertifiedTape (w x).1) : CertifiedTape (crowdedSum w sh).1 ∧
      (crowdedSum w sh).1.read=∑ x,if (sh x).1 then (w x).1.read else 0 := by
  let f:=crowdedCell w sh
  let r:=(tabulate f).1
  have hr : r.ok := by intro x;rw [fetch_tabulate];exact (crowdedCell_spec w sh x (hw x)).1
  have H := pathTotal_spec r hr (List.finRange n)
  constructor
  · exact H.1
  · change (pathTotal r (List.finRange n)).1.read=_
    rw [H.2]
    unfold cost
    rw [← List.sum_toFinset _ (List.nodup_finRange n)]
    simp only [List.toFinset_finRange]
    apply Finset.sum_congr rfl
    intro x _
    change ((tabulate f).1.fetch x).1.read=_
    rw [fetch_tabulate]
    exact (crowdedCell_spec w sh x (hw x)).2

def crowdedSumBill (n s K L : ℕ) :=
  1+n*(K+L+6)+(n+1)*(n+2)+3 + (2+n*(2*n+qUnit (pathWidth s n)+6))+3

theorem crowdedSum_work (w : Fin n→Fraction×ℕ) (sh : Fin n→Bool×ℕ)
    (s K L : ℕ) (hw : ∀ x,CertifiedTape (w x).1) (hs : ∀ x,Short s (w x).1.read)
    (cw : ∀ x,(w x).2≤K) (cs : ∀ x,(sh x).2≤L) :
    (crowdedSum w sh).1.width≤pathWidth s n ∧ (crowdedSum w sh).2≤crowdedSumBill n s K L := by
  let f:=crowdedCell w sh
  let r:=(tabulate f).1
  have hr : r.ok := by intro x;rw [fetch_tabulate];exact (crowdedCell_spec w sh x (hw x)).1
  have hs' (x : Fin n) : Short s (r.point x) := by
    change Short s (r.fetch x).1.read
    rw [fetch_tabulate,(crowdedCell_spec w sh x (hw x)).2]
    split
    · exact hs x
    · exact Short.zero
  have hcell (x : Fin n) : (f x).2≤K+L+3 := by
    change (w x).2+(sh x).2+3≤_
    have h₁:=cw x;have h₂:=cs x;omega
  have A:=tabulate_work f (K+L+3) hcell
  have B:=pathTotal_work r hr hs' (List.finRange n) (by simp : (List.finRange n).length≤n)
  have P:=pathTotal_spec r hr (List.finRange n)
  have H := path_window r.point hs' (List.finRange n) (by simp : (List.finRange n).length≤n)
  constructor
  · change (pathTotal r (List.finRange n)).1.width≤_
    exact P.1.2 _ (P.2 ▸ H)
  · change (tabulate f).2+(pathTotal r (List.finRange n)).2+3≤_
    rw [List.length_finRange] at B
    rw [show K+L+3+3=K+L+6 by omega] at A
    unfold crowdedSumBill;omega

def crowdedOne (w : Fin n→Fraction×ℕ) (sh : Fin n→Bool×ℕ) (limit : Fraction) : Bool×ℕ :=
  let q:=crowdedSum w sh
  let h:=leQ limit q.1
  (h.1,q.2+h.2+3)

def terminalCrowded (w : Fin a→Fin n→Fraction×ℕ) (sh : Fin a→Fin n→Fin n→Bool×ℕ)
    (limit : Fraction) : Bool×ℕ :=
  anyQ (fun i=>anyQ (fun x=>crowdedOne (w i) (sh i x) limit) (List.finRange n)) (List.finRange a)

theorem crowdedOne_read (w : Fin n→Fraction×ℕ) (sh : Fin n→Bool×ℕ) {limit : Fraction}
    (hw : ∀ x,CertifiedTape (w x).1) (hl : CertifiedTape limit) :
    (crowdedOne w sh limit).1=true ↔ limit.read≤∑ x,if (sh x).1 then (w x).1.read else 0 := by
  change (leQ limit (crowdedSum w sh).1).1=true ↔ _
  rw [leQ_read hl.1 (crowdedSum_spec w sh hw).1.1,(crowdedSum_spec w sh hw).2]

theorem terminalCrowded_read (w : Fin a→Fin n→Fraction×ℕ) (sh : Fin a→Fin n→Fin n→Bool×ℕ)
    {limit : Fraction} (hw : ∀ i x,CertifiedTape (w i x).1) (hl : CertifiedTape limit) :
    (terminalCrowded w sh limit).1=true ↔
    ∃ i x, limit.read≤∑ y,if (sh i x y).1 then (w i y).1.read else 0 := by
  simp only [terminalCrowded,anyQ_true,List.mem_finRange,true_and,crowdedOne_read _ _ (hw _) hl]

def crowdedOneBill (n s K L W : ℕ) := crowdedSumBill n s K L+terminalCompareBill (max W (pathWidth s n))+3

theorem crowdedOne_work (w : Fin n→Fraction×ℕ) (sh : Fin n→Bool×ℕ) (limit : Fraction)
    (s K L W : ℕ) (hw : ∀ x,CertifiedTape (w x).1) (hs : ∀ x,Short s (w x).1.read)
    (cw : ∀ x,(w x).2≤K) (cs : ∀ x,(sh x).2≤L) (hl : limit.width≤W) :
    (crowdedOne w sh limit).2≤crowdedOneBill n s K L W := by
  obtain ⟨u,v⟩:=crowdedSum_work w sh s K L hw hs cw cs
  have H := leQ_work limit (crowdedSum w sh).1 (hl.trans (le_max_left W (pathWidth s n)))
    (u.trans (le_max_right W (pathWidth s n)))
  change (crowdedSum w sh).2+(leQ limit (crowdedSum w sh).1).2+3≤_
  change (leQ limit (crowdedSum w sh).1).2≤terminalCompareBill (max W (pathWidth s n)) at H
  unfold crowdedOneBill;omega

theorem terminalCrowded_work (w : Fin a→Fin n→Fraction×ℕ) (sh : Fin a→Fin n→Fin n→Bool×ℕ)
    (limit : Fraction) (s K L W : ℕ) (hw : ∀ i x,CertifiedTape (w i x).1)
    (hs : ∀ i x,Short s (w i x).1.read) (cw : ∀ i x,(w i x).2≤K)
    (cs : ∀ i x y,(sh i x y).2≤L) (hl : limit.width≤W) :
    (terminalCrowded w sh limit).2≤1+a*((1+n*(crowdedOneBill n s K L W+3))+3) := by
  let f (i : Fin a):=anyQ (fun x=>crowdedOne (w i) (sh i x) limit) (List.finRange n)
  have C (i : Fin a) := (finiteQ_charge _ (List.finRange n) (crowdedOneBill n s K L W)
    (fun x _=>crowdedOne_work _ _ _ s K L W (hw i) (hs i) (cw i) (cs i x) hl)).2.1
  change (anyQ f (List.finRange a)).2≤_
  have H := (finiteQ_charge f (List.finRange a) (1+n*(crowdedOneBill n s K L W+3))
    (fun i _=>by simpa only [List.length_finRange] using C i)).2.1
  simpa only [List.length_finRange] using H

#print axioms terminalCrowded_read
#print axioms terminalCrowded_work
end KiwiLean.R412.BitWork
