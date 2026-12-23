import KiwiLean.R412.SearchFiniteQSum
import KiwiLean.R412.RationalJoint
import KiwiLean.R412.ChartWord
/-! Read real route costs from the actual repeated chart-leg stream.
Arithmetic is on normalized deterministic fraction tapes. The per-route
bound grows linearly in the number of summands at a common input width. -/
set_option autoImplicit false
set_option maxHeartbeats 320000
namespace KiwiLean.R412.Routing.Diagram.Search.BoardMeter
open BitWork Bump.Exact
variable {X E L:Type}
abbrev Entry (X L E:Type) := Route L×ChartWord X E×Bool
def priceTape (d:E→X→X→Fraction×ℕ) (w:ChartWord X E) :=
  sumValues (fun p:E×X×X=>d p.1 p.2.1 p.2.2) w
theorem wordPrice (d:E→X→X→ℚ) (w:ChartWord X E):
    Board.price w.parts d=(w.map (fun p=>d p.1 p.2.1 p.2.2)).sum := by
  let f:=fun p:E×X×X=>d p.1 p.2.1 p.2.2
  change (∑i,f (w.get i))=(w.map f).sum
  rw [←List.sum_ofFn]
  change (List.ofFn (f ∘ w.get)).sum=_
  rw [←List.map_ofFn,List.ofFn_get]
theorem priceTape_valid (d:E→X→X→Fraction×ℕ) (w:ChartWord X E)
    (V:∀e x y,(d e x y).1.valid) : (priceTape d w).1.valid := by
  let f:=fun p:E×X×X=>d p.1 p.2.1 p.2.2
  change (sumWire (gather f w).1).1.valid
  have W (u:Fraction) (hu:u∈(gather f w).1) : u.valid := by
    rw [gather_rows,List.mem_map] at hu
    obtain ⟨p,_,rfl⟩:=hu;exact V ..
  exact (sumWire_read _ W).1.1 
def sumBill (L w c:ℕ):=(1+L*(c+3))+(2+L*(qUnit (sumCap L w)+3))+3
theorem priceTape_spec (d:E→X→X→Fraction×ℕ) (v:ChartWord X E) (w c:ℕ)
    (V:∀e x y,(d e x y).1.valid ∧ (d e x y).1.width≤w ∧ (d e x y).2≤c):
    (priceTape d v).1.read=Board.price v.parts (fun e x y=>(d e x y).1.read) ∧
    (priceTape d v).1.width≤sumCap v.length w ∧ (priceTape d v).2≤sumBill v.length w c := by
  rw [wordPrice]
  exact sumValues_spec _ v w c (fun p _=>V p.1 p.2.1 p.2.2)
def splitPrice (d:E→X→X→Fraction×ℕ) (b:Fraction×ℕ) (p:Entry X L E) :=
  let v:=priceTape d p.2.1;let q:=quotQ v.1 b.1
  (q.1,v.2+b.2+q.2+4)
def priceWidth (L w:ℕ):=3*(sumCap L w+w+1)+1
def divideBill (L w c:ℕ):=sumBill L w c+c+quotCap (sumCap L w+w)+4
theorem splitPrice_spec (d:E→X→X→Fraction×ℕ) (b:Fraction×ℕ) (p:Entry X L E) (w c:ℕ)
    (V:∀e x y,(d e x y).1.valid ∧ (d e x y).1.width≤w ∧ (d e x y).2≤c)
    (B:b.1.width≤w) (C:b.2≤c) :
    let z:=splitPrice d b p
    z.1.valid ∧ z.1.read=Board.price p.2.1.parts (fun e x y=>(d e x y).1.read)/b.1.read ∧
      z.1.width≤priceWidth p.2.1.length w ∧ z.2≤divideBill p.2.1.length w c := by
  let v:=priceTape d p.2.1;let l:=p.2.1.length
  have P:=priceTape_spec d p.2.1 w c V
  have G:=quotQ_read v.1 b.1
  have K:=quotQ_cost (a:=v.1) (b:=b.1) (w:=sumCap l w+w)
    (P.2.1.trans (Nat.le_add_right ..)) (B.trans (Nat.le_add_left ..))
  exact ⟨G.2.1,G.1.trans (congrArg (· / b.1.read) P.1),K.1,
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add P.2.2 C) K.2) _⟩
#print axioms priceTape_spec
#print axioms splitPrice_spec
end KiwiLean.R412.Routing.Diagram.Search.BoardMeter
