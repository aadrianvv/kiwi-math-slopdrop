import KiwiLean.R412.SearchTapeObjectiveSize
import KiwiLean.R412.SearchTapePhysicalBox
import KiwiLean.R412.SearchTapeLexCost

/-! No optimization primitive: this program consumes just the materialized
LP rows and the direction array and returns the original lexicographic
basic optimizer, with a uniform polynomial bit bill on every feasible call. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive
variable {r m : ℕ}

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
  have hs : ∀j,Short g (c.point j) := by intro j; dsimp only [g]; rw [E]; exact ExactLP.input_short s c.point j
  let z:=selectWords ps g c
  have Z:=selectWords_charge P ps c g base ok co all box H feas hs K power
  have zb : z.2≤selectBill m r ps.length (s+m*(w+1)) K :=
    Z.trans (by unfold selectBill sweepBill lockSize; dsimp only [g]; gcongr)
  have fz : f.2≤sizeBill m w := objectiveSize_work c w co cs
  change f.2+z.2+s+f.1+3≤_; unfold oracleBill; omega

section
variable {α:Type} {s:α→ℕ}
private theorem meterInv {v0:α→ℕ} (h0:Growth s v0) :
    Growth s (fun a=>invBill (v0 a)) :=by
  exact (Growth.add (Growth.mul (Growth.const 500) (Growth.pow (Growth.add h0 (Growth.const 2)) 3)) (Growth.const 3))

private theorem meterChunk {f0:α→ℕ} (h0:Growth s f0) :
    Growth s (fun a=>chunkBill (f0 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (meterInv h0) (Growth.mul (Growth.const 25) (Growth.add (Growth.mul (Growth.const 2) (Growth.add h0 (Growth.const 1))) (Growth.const 1)))) (Growth.add (Growth.const 1) (Growth.mul (Growth.const 20) (Growth.add h0 (Growth.const 3))))) (Growth.add (Growth.const 1) (Growth.mul (Growth.const 5) (Growth.add h0 (Growth.const 3))))) (Growth.mul (Growth.const 3) (Growth.add h0 (Growth.const 3)))) (Growth.const 6))

private theorem meterSize {f0 f1:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) :
    Growth s (fun a=>sizeBill (f0 a) (f1 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul h0 (Growth.add (Growth.add (Growth.mul (Growth.const 2) h0) (meterChunk (Growth.add h1 (Growth.const 1)))) (Growth.const 7)))) (Growth.add (Growth.add (Growth.const 1) (Growth.mul (Growth.const 2) (Growth.mul h0 (Growth.add h1 (Growth.const 1))))) (Growth.mul (Growth.const 3) h0))) (Growth.mul h0 (Growth.add h1 (Growth.const 1)))) (Growth.mul (Growth.add h0 (Growth.const 1)) (Growth.add h0 (Growth.const 2)))) (Growth.const 5))

end

theorem oracleCost_growth {α : Type} {n m r p s w : α→ℕ} (K : ℕ)
    (M : Growth n m) (R : Growth n r) (P : Growth n p) (S : Growth n s) (W : Growth n w) :
    Growth n (fun i=>oracleBill (m i) (r i) (p i) (s i) (w i) K) := by
  have V:=M.mul (W.add (Growth.const 1))
  have L:=selectCost_growth K M R P (S.add V)
  exact ((((meterSize M W).add L).add S).add V).add (Growth.const 3)

#print axioms oracleWords_work
#print axioms oracleWords_read
#print axioms oracleCost_growth
end KiwiLean.R412.BitWork
