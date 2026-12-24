import KiwiLean.R412.SearchTapeOracle
/-! An actual signed-word optimizer, including construction of its objective
precision and all lexical face locks.  No optimizer, coefficient-growth
exponent, or per-run complexity certificate is an input. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Adaptive
private theorem uniformOracleBill (u:ℕ):∃K:ℕ,∀m r p b w,oracleBill m r p b w u≤(m+r+p+b+w+2)^K:=by
  let size (x:ℕ×ℕ×ℕ×ℕ×ℕ):=x.1+x.2.1+x.2.2.1+x.2.2.2.1+x.2.2.2.2
  obtain ⟨K,H⟩:=oracleCost_growth (n:=size) u
    (m:=fun x=>x.1) (r:=fun x=>x.2.1) (p:=fun x=>x.2.2.1) (s:=fun x=>x.2.2.2.1) (w:=fun x=>x.2.2.2.2)
    (Growth.small (fun _=>by dsimp only [size];omega)) (Growth.small (fun _=>by dsimp only [size];omega))
    (Growth.small (fun _=>by dsimp only [size];omega)) (Growth.small (fun _=>by dsimp only [size];omega))
    (Growth.small (fun _=>by dsimp only [size];omega))
  exact ⟨K,fun m r p b w=>H (m,r,p,b,w)⟩
theorem signed_complete_optimizer : ∃K:ℕ,∀{m r:ℕ} (P:System (Fin r) m) (ps:List (Fin r×Inequality m))
    (c:TapeRow m) (b w:ℕ),HoldsRows P ps→inputOK ps→c.ok→(∀j,j∈ps.map Prod.fst)→P.box→P.bits b→
    (∃x,P.feasible x)→(∀j,Short w (c.point j))→
    (oracleWords ps b c).1.ok ∧ (oracleWords ps b c).1.point=ExactLP.oracle P (ps.map Prod.fst) b c.point ∧
    P.feasible (oracleWords ps b c).1.point ∧ P.basic (oracleWords ps b c).1.point ∧
      (∀y,P.feasible y→dot c.point (oracleWords ps b c).1.point≤dot c.point y) ∧
      (oracleWords ps b c).2≤(m+r+ps.length+b+w+2)^K := by
  obtain ⟨u,pow⟩:=minCost_power
  obtain ⟨K,B⟩:=uniformOracleBill u
  refine ⟨K,?_⟩
  intro m r P ps c b w base ok co all box hb existsX cs
  have E:=oracleWords_read P ps c b base ok co
  have fee:=(oracleWords_work P ps c b w u base ok co all box hb existsX cs pow).trans (B ..)
  obtain ⟨x,hx⟩:=existsX
  obtain ⟨L,bas,_⟩:=ExactLP.oracle_spec all box hb hx
  refine ⟨E.1,E.2,?_,?_,?_,fee⟩
  · rw [E.2];exact L.feasible _
  · rw [E.2];exact bas _
  rw [E.2];exact L.best c.point
#print axioms signed_complete_optimizer
end KiwiLean.R412.BitWork
