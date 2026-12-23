import KiwiLean.R412.SearchForestSourceCells
import KiwiLean.R412.SearchForestActualDeck

/-! The once-per-instance forest phase of the search. Start at the literal raw
Boolean adjacency matrix, copy and address every input cell, materialize all
shapes and all their owner words, and run every graph/demand/price round.
No model embedding, successful guess or weighted-forest oracle is supplied. -/
set_option autoImplicit false
open SimpleGraph
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
open Stretch.Cone.Run Stretch
variable {X:Type} [Fintype X] [DecidableEq X]

def rawForestDeck (h:ℕ) (g:Adj X) (xs:List X) (o:X) :=
  let a:=matrixCells (sourceEdge g) xs
  let d:=compileForestDeck h a.1 xs o
  (d.1,a.2*(xs.length+2)^2+d.2+3)

/-- Every possible prepared row of a given raw graph has its exact canonical
forest in a single produced deck; the charge for producing the *whole deck*
is bounded by a fixed power in the number of source vertices. -/
theorem whole_raw_forest_deck (h:ℕ) : ∃k:ℕ,∀ {X:Type} [Fintype X] [DecidableEq X]
    (g:Adj X) (xs:List X) (o:X) (G:SimpleGraph X), (∀x,x∈xs)→xs.Nodup→
    Represents g G→G.Connected→2≤Fintype.card X→
    let d:=rawForestDeck h g xs o
    d.2≤(Fintype.card X+2)^k ∧ ∀(b:Shape h) (c:b.Clues X), ∃arr:List (PegForest b X), ⟨b,arr⟩∈d.1 ∧
      ∃p, pegFun o p=c.1 ∧ (p,Shape.PreparedRow.rowRecords (b:=b) (g:=g) (xs:=xs) (c:=c) o)∈arr := by
  obtain ⟨K,hK⟩:=whole_actual_forest_deck h
  have n:=VisitGrowth.self (id:ℕ→ℕ); have z:=n.add (VisitGrowth.const 2)
  have read:VisitGrowth id (fun i:ℕ=>arcEntryCost i 1) :=
    (((((n.add (VisitGrowth.const 1)).pow 2).mul (VisitGrowth.const (1+10))).add n).add (VisitGrowth.const 3))
  obtain ⟨k,hk⟩:=(((read.mul (z.pow 2)).add (z.pow K)).add (VisitGrowth.const 3))
  refine ⟨k,?_⟩; intro X _ _ g xs o G hv hx H hg hn
  let a:=matrixCells (sourceEdge g) xs
  have eq:edgeVal (rowEdge a.1)=g:=matrixCells_eq g xs hv
  have sz:=listing_size xs hv hx
  have cnt:a.1.length≤Fintype.card X^2:=by rw [show a.1.length=xs.length^2 from matrixCells_count ..,sz]
  have work:a.2≤arcEntryCost (Fintype.card X) 1:=by rw [←sz]; exact matrixCells_work _ _ (by intros; rfl) xs
  have d:=hK a.1 xs o G hv hx cnt (eq.symm ▸ H) hg hn
  refine ⟨?_,?_⟩
  · change a.2*(xs.length+2)^2+(compileForestDeck h a.1 xs o).2+3≤_
    rw [sz]; exact (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ work) d.1) 3).trans (hk _)
  · intro b c; obtain ⟨arr,ha,p,hp,hm⟩:=d.2 b c
    exact ⟨arr,ha,p,hp,eq ▸ hm⟩
#print axioms whole_raw_forest_deck
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter

