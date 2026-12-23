import KiwiLean.R412.SearchTapeMinimumPowers

/-! A single exponent for every exact objective, including all of the
bounded-denominator back-construction, the successful and unsuccessful
individual gates, and all stored face locks. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
namespace KiwiLean.R412.BitWork
open Adaptive
variable {m r : ℕ}

def minBill (m r p a s : ℕ) :=
  let b:=ExactLP.valueBits m r s
  exactWordBill b (testFaceBill m r p a s)+unscaleBill (s+m) (exactWordWidth b)+3

theorem minWord_work (P : System (Fin r) m) (ps : List (Fin r×Inequality m))
    (rs : List (Inequality m)) (c : TapeRow m) (s : ℕ)
    (base : HoldsRows P ps) (ok : inputOK ps) (bok : fitBank rs) (co : c.ok)
    (hb : P.bits s) (hr : ExactLP.FitBits (rs.map entered) (ExactLP.queryBits m r s))
    (hc : ∀j,Short s (c.point j)) :
    (minWord ps rs c s).2≤minBill m r ps.length rs.length s := by
  let b:=ExactLP.valueBits m r s
  let test:=ExactLP.test P (ps.map Prod.fst) s (rs.map entered) c.point
  let test':=testFace ps rs c s; let z:=exactWord test' b
  have K:=exactWord_limits test test' (fun u h=>testFace_read P ps rs c s u h.1 base ok bok co)
    b _ (fun u h hq=>testFace_work P ps rs c s u base ok bok co hb hr hc h hq)
  have Z:=unscaleWord_work (s+m) (exactWordWidth b) z.1 K.1
  exact Nat.add_le_add_right (Nat.add_le_add K.2 Z) 3

attribute [local irreducible] digitalBill

theorem minCost_growth {α : Type} {n m r p a s : α→ℕ}
    (M : Growth n m) (R : Growth n r) (P : Growth n p) (A : Growth n a) (S : Growth n s) :
    Growth n (fun i=>minBill (m i) (r i) (p i) (a i) (s i)) := by
  let m':=Routing.Diagram.Search.StaticMeter.Growing.mk m M
  let r':=Routing.Diagram.Search.StaticMeter.Growing.mk r R
  let p':=Routing.Diagram.Search.StaticMeter.Growing.mk p P
  let a':=Routing.Diagram.Search.StaticMeter.Growing.mk a A
  let s':=Routing.Diagram.Search.StaticMeter.Growing.mk s S
  let b:=DigitalGrowth.bound_valueBits m' r' s'
  let probe:=DigitalGrowth.bound_testFaceBill m' r' p' a' s'
  let cap:=DigitalGrowth.bound_exactWordBill b probe
  let width:=DigitalGrowth.bound_exactWordWidth b
  let recover:=DigitalGrowth.bound_unscaleBill (s'+m') width
  exact ((cap+recover+3:Routing.Diagram.Search.StaticMeter.Growing n)).bound

theorem minCost_power : ∃K : ℕ,∀m r p a s,minBill m r p a s≤(m+r+p+a+s+2)^K := by
  let size (x : ℕ×ℕ×ℕ×ℕ×ℕ):=x.1+x.2.1+x.2.2.1+x.2.2.2.1+x.2.2.2.2
  obtain ⟨K,H⟩:=minCost_growth (n:=size)
    (m:=fun x=>x.1) (r:=fun x=>x.2.1) (p:=fun x=>x.2.2.1) (a:=fun x=>x.2.2.2.1) (s:=fun x=>x.2.2.2.2)
    (Growth.small (fun _=>by dsimp only [size]; omega)) (Growth.small (fun _=>by dsimp only [size]; omega))
    (Growth.small (fun _=>by dsimp only [size]; omega)) (Growth.small (fun _=>by dsimp only [size]; omega))
    (Growth.small (fun _=>by dsimp only [size]; omega))
  exact ⟨K,fun m r p a s=>H (m,r,p,a,s)⟩

#print axioms minWord_work
#print axioms minCost_power
end KiwiLean.R412.BitWork
