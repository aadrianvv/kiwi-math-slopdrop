import KiwiLean.R412.SearchForestRawBits
import KiwiLean.R412.SearchForestActualDeck

/-! A complete materialized forest deck starting at an ordinary row-major bit
string. Vertex names are literal bounded natural numbers; the finite carrier
enumeration, tag addresses, edge accesses, peg words and all binary pricing
rounds are charged uniformly for every candidate. -/
set_option autoImplicit false
open SimpleGraph
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
open Stretch.Cone.Run Stretch
def tapeForestDeck (h n:ℕ) (bits:List Bool) (o:Fin n) :=
  let a:=tapeCells n bits
  let d:=compileForestDeck h a.1 (List.finRange n) o
  (d.1,a.2*(n+2)^2+d.2+(n+2)^2)

/-- The only problem-dependent assumptions are validity and connectedness of
the source matrix. No data are supplied for any augmented forest. -/
theorem whole_tape_forest_deck (h:ℕ) : ∃k:ℕ,∀ (n:ℕ) (bits:List Bool) (o:Fin n) (G:SimpleGraph (Fin n)),
    bits.length=n^2→Represents (flatAdj bits) G→G.Connected→2≤n→
    let d:=tapeForestDeck h n bits o
    d.2≤(n+2)^k ∧ ∀(b:Shape h) (c:b.Clues (Fin n)), ∃arr:List (PegForest b (Fin n)), ⟨b,arr⟩∈d.1 ∧
      ∃p, pegFun o p=c.1 ∧
        (p,Shape.PreparedRow.rowRecords (b:=b) (g:=flatAdj bits) (xs:=List.finRange n) (c:=c) o)∈arr := by
  obtain ⟨K,hK⟩:=whole_actual_forest_deck h
  have n:=VisitGrowth.self (id:ℕ→ℕ); have z:=n.add (VisitGrowth.const 2)
  have read:VisitGrowth id tapeReadCost :=
    ((((VisitGrowth.const 3).mul (n.pow 2)).add (VisitGrowth.const 2)).add ((VisitGrowth.const 220).mul (z.pow 2)))
  have cells:VisitGrowth id (fun i=>arcEntryCost i (tapeReadCost i)) :=
    (((((n.add (VisitGrowth.const 1)).pow 2).mul (read.add (VisitGrowth.const 10))).add n).add (VisitGrowth.const 3))
  obtain ⟨k,hk⟩:=(((cells.mul (z.pow 2)).add (z.pow K)).add (z.pow 2))
  refine ⟨k,?_⟩; intro n bits o G L H hg hn
  let a:=tapeCells n bits
  have e:edgeVal (rowEdge a.1)=flatAdj bits:=tapeCells_eq n bits
  have w:=tapeCells_work n bits L.le
  have ha:a.1.length≤Fintype.card (Fin n)^2:=by rw [Fintype.card_fin]; exact w.1.le
  have hn':2≤Fintype.card (Fin n):=by simpa only [Fintype.card_fin] using hn
  have d:=hK a.1 (List.finRange n) o G List.mem_finRange (List.nodup_finRange _) ha (e.symm ▸ H) hg hn'
  have cost:=d.1; rw [Fintype.card_fin] at cost
  refine ⟨?_,?_⟩
  · exact (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ w.2) cost) _).trans (hk _)
  · intro b c; obtain ⟨arr,hm,p,hp,hf⟩:=d.2 b c
    exact ⟨arr,hm,p,hp,e ▸ hf⟩
#print axioms whole_tape_forest_deck
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter

