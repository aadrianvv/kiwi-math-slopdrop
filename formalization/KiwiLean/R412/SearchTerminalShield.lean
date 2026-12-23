import KiwiLean.R412.SearchTerminalBalls
import KiwiLean.R412.GuardNames

/-! Measured finite shield test: actual forbidden/auxiliary bit tables and
encoded distance reads, every y,u in finite source order. No assumption
that the proposed cut or underlying trial is genuine. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open scoped Classical
variable {n : ℕ}

def shieldPair (d : Fin n→Fin n→Fraction×ℕ) (C : Fraction)
    (aux : Fin n→Bool×ℕ) (x y u : Fin n) : Bool×ℕ :=
  let p:=d x u
  let q:=d x y
  let g:=aux u
  let b:=mulQ C q.1
  let v:=leQ p.1 b.1
  (g.1&&v.1,p.2+q.2+g.2+b.2+v.2+5)

def shieldAt (d : Fin n→Fin n→Fraction×ℕ) (C : Fraction)
    (forbid aux : Fin n→Bool×ℕ) (x y : Fin n) : Bool×ℕ :=
  let f:=forbid y
  let p:=anyQ (shieldPair d C aux x y) (List.finRange n)
  (!f.1||p.1,f.2+p.2+3)

def terminalShield (d : Fin n→Fin n→Fraction×ℕ) (C : Fraction)
    (tag forbid aux : Fin n→Bool×ℕ) (x : Fin n) : Bool×ℕ :=
  let t:=tag x
  let p:=everyQ (shieldAt d C forbid aux x) (List.finRange n)
  (t.1&&p.1,t.2+p.2+3)

theorem shieldPair_read (d : Fin n→Fin n→Fraction×ℕ) (C : Fraction)
    (aux : Fin n→Bool×ℕ) (x y u : Fin n) (hd : ∀ i j,CertifiedTape (d i j).1) :
    (shieldPair d C aux x y u).1=true ↔ (aux u).1=true ∧ (d x u).1.read≤C.read*(d x y).1.read := by
  change ((aux u).1&&(leQ (d x u).1 (mulQ C (d x y).1).1).1)=true ↔ _
  rw [Bool.and_eq_true,leQ_read (hd x u).1 (mulQ_valid ..),mulQ_read]

theorem terminalShield_read (d : Fin n→Fin n→Fraction×ℕ) (C : Fraction)
    (tag forbid aux : Fin n→Bool×ℕ) (x : Fin n) (hd : ∀ i j,CertifiedTape (d i j).1) :
    (terminalShield d C tag forbid aux x).1=true ↔ (tag x).1=true ∧
      ∀ y,(forbid y).1=true → ∃ u,(aux u).1=true ∧ (d x u).1.read≤C.read*(d x y).1.read := by
  change ((tag x).1&&(everyQ (shieldAt d C forbid aux x) (List.finRange n)).1)=true ↔ _
  rw [Bool.and_eq_true,everyQ_true]
  simp only [List.mem_finRange,true_implies]
  apply and_congr Iff.rfl
  refine forall_congr' fun y=>?_
  change (! (forbid y).1 || (anyQ (shieldPair d C aux x y) (List.finRange n)).1)=true ↔ _
  rw [Bool.or_eq_true,anyQ_true]
  simp only [List.mem_finRange,true_and,shieldPair_read d C aux x y _ hd]
  cases (forbid y).1 <;> simp

def shieldPairBill (W K : ℕ) := 3*K+qUnit W+terminalCompareBill (3*W+1)+5

theorem shieldPair_work (d : Fin n→Fin n→Fraction×ℕ) (C : Fraction)
    (aux : Fin n→Bool×ℕ) (x y u : Fin n) (W K : ℕ)
    (wd : ∀ i j,(d i j).1.width≤W) (wC : C.width≤W)
    (cd : ∀ i j,(d i j).2≤K) (ca : ∀ i,(aux i).2≤K) :
    (shieldPair d C aux x y u).2≤shieldPairBill W K := by
  have B:=mulQ_work C (d x y).1 wC (wd x y)
  have wB:=raw_prod_width wC (wd x y)
  have D:=leQ_work (d x u).1 (mulQ C (d x y).1).1 ((wd x u).trans (by omega)) wB
  have hp:=cd x u;have hq:=cd x y;have hg:=ca u
  change (d x u).2+(d x y).2+(aux u).2+(mulQ C (d x y).1).2+
    (leQ (d x u).1 (mulQ C (d x y).1).1).2+5≤_
  unfold shieldPairBill terminalCompareBill
  omega

theorem terminalShield_work (d : Fin n→Fin n→Fraction×ℕ) (C : Fraction)
    (tag forbid aux : Fin n→Bool×ℕ) (x : Fin n) (W K : ℕ)
    (wd : ∀ i j,(d i j).1.width≤W) (wC : C.width≤W)
    (cd : ∀ i j,(d i j).2≤K) (ca : ∀ i,(aux i).2≤K)
    (cf : ∀ i,(forbid i).2≤K) (ct : ∀ i,(tag i).2≤K) :
    (terminalShield d C tag forbid aux x).2≤K+(1+n*(K+(1+n*(shieldPairBill W K+3))+6))+3 := by
  have R (y : Fin n) : (shieldAt d C forbid aux x y).2≤K+(1+n*(shieldPairBill W K+3))+3 := by
    have H := (finiteQ_charge _ (List.finRange n) (shieldPairBill W K)
      (fun u _=>shieldPair_work d C aux x y u W K wd wC cd ca)).2.1
    rw [List.length_finRange] at H
    change (forbid y).2+(anyQ (shieldPair d C aux x y) (List.finRange n)).2+3≤_
    have hf:=cf y;omega
  have H := (finiteQ_charge _ (List.finRange n) (K+(1+n*(shieldPairBill W K+3))+3) (fun y _=>R y)).1
  rw [List.length_finRange] at H
  change (tag x).2+(everyQ (shieldAt d C forbid aux x) (List.finRange n)).2+3≤_
  have hs:=ct x
  have e : K+(1+n*(shieldPairBill W K+3))+3+3=K+(1+n*(shieldPairBill W K+3))+6 := by omega
  rw [e] at H
  omega

#print axioms terminalShield_read
#print axioms terminalShield_work
end KiwiLean.R412.BitWork
