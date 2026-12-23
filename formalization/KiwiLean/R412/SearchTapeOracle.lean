import KiwiLean.R412.SearchTapeObjectiveSize
import KiwiLean.R412.SearchTapeLexCost

/-! No optimization primitive: this program consumes just the materialized
LP rows and the direction array and returns the original lexicographic
basic optimizer, with a uniform polynomial bit bill on every feasible call. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive
variable {r m : ℕ}

def oracleWords (ps : List (Fin r×Inequality m)) (s : ℕ) (c : TapeRow m) :=
  let v:=objectiveSize c
  let z:=selectWords ps (s+v.1) c
  (z.1,v.2+z.2+s+v.1+3)

theorem oracleWords_read (P : System (Fin r) m) (ps : List (Fin r×Inequality m))
    (c : TapeRow m) (s : ℕ) (base : HoldsRows P ps) (ok : inputOK ps) (co : c.ok) :
    (oracleWords ps s c).1.ok ∧ (oracleWords ps s c).1.point=ExactLP.oracle P (ps.map Prod.fst) s c.point := by
  have H:=selectWords_read P ps c (s+(objectiveSize c).1) base ok co
  simpa only [oracleWords,ExactLP.oracle,objectiveSize_read] using H

def oracleBill (m r p s w K : ℕ) := sizeBill m w+selectBill m r p (s+m*(w+1)) K+s+m*(w+1)+3

theorem oracleWords_work (P : System (Fin r) m) (ps : List (Fin r×Inequality m))
    (c : TapeRow m) (s w K : ℕ) (base : HoldsRows P ps) (ok : inputOK ps) (co : c.ok)
    (all : ∀j,j∈ps.map Prod.fst) (box : P.box) (hb : P.bits s) (feas : ∃x,P.feasible x)
    (cs : ∀j,Short w (c.point j)) (power : ∀m r p a s,minBill m r p a s≤(m+r+p+a+s+2)^K) :
    (oracleWords ps s c).2≤oracleBill m r ps.length s w K := by
  let f:=objectiveSize c; let g:=s+f.1
  have E : f.1=ExactLP.inputBits c.point:=objectiveSize_read c
  have W : f.1≤m*(w+1) := E ▸ ExactLP.inputBits_le cs
  have G : s≤g := Nat.le_add_right ..
  have H : P.bits g := fun i=>⟨(hb i).1.mono G,fun j=>((hb i).2 j).mono G⟩
  have hs : ∀j,Short g (c.point j) := by dsimp [g]; rw [E]; exact ExactLP.input_short ..
  let z:=selectWords ps g c
  have Z:=selectWords_charge P ps c g base ok co all box H feas hs K power
  have zb : z.2≤selectBill m r ps.length (s+m*(w+1)) K :=
    Z.trans (by unfold selectBill sweepBill lockSize; dsimp only [g]; gcongr)
  have fz : f.2≤sizeBill m w := objectiveSize_work c w co cs
  change f.2+z.2+s+f.1+3≤_; unfold oracleBill; omega

theorem oracleCost_growth {α : Type} {n m r p s w : α→ℕ} (K : ℕ)
    (M : Growth n m) (R : Growth n r) (P : Growth n p) (S : Growth n s) (W : Growth n w) :
    Growth n (fun i=>oracleBill (m i) (r i) (p i) (s i) (w i) K) := by
  unfold oracleBill sizeBill chunkBill invBill
  repeat' first | assumption | apply selectCost_growth | apply Growth.const | apply Growth.add | apply Growth.mul | apply Growth.pow

#print axioms oracleWords_work
#print axioms oracleWords_read
#print axioms oracleCost_growth
end KiwiLean.R412.BitWork
