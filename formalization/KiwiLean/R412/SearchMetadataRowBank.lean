import KiwiLean.R412.SearchMetadataBank
import KiwiLean.R412.SearchForestActualIndex
import KiwiLean.R412.SearchRawOutput

/-! Binding of all physical matrices to the shipped source and arbitrary
forest ordinal, with a true cost cap for each adjacency probe. Assumptions
apply to the input graph, never to the quality of the candidate. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 420000
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Markers Stretch.Cone.Run Spread StaticMeter ForestMeter
variable {X:Type} [Fintype X] [DecidableEq X] {h D:ℕ} {b:Shape h} {g:Adj X}
  {xs:List X} {c:b.Clues X}
abbrev BankTree := TreeId (b:=b) (X:=X)
theorem baked_source (edge:EdgeQ (b.Points (X:=X))) (cst width:ℕ) (H:edgeVal edge=b.augmented g c) (o:X):
    (bakeGraph edge cst width (b.points xs)).1=
      (rowBank (b:=b) (g:=g) (c:=c) (xs:=xs) o).source.1 := by rw [bakeGraph,H];rfl
theorem baked_ordinal (ts:List (Result (b.Points (X:=X)))) (o:X)
    (F:ts=rowRecords (b:=b) (g:=g) (c:=c) (xs:=xs) o) (cst width:ℕ) (i:BankTree (b:=b) (X:=X)) :
    (treeBankRead (bakeTreeDeck ts (b.points xs) cst width (count (b:=b) (X:=X)^2)).1 width i).1=
      ((rowBank (b:=b) (g:=g) (c:=c) (xs:=xs) o).trees[i.val]).1 := by
  rw [treeBankRead_val,F]
  simp only [rowBank,ForestRead.bake,Vector.getElem_ofFn]
theorem baked_bounds (o:X) (hv:∀u,u∈xs) (i:BankTree (b:=b) (X:=X)) :
    let a:=rowBank (b:=b) (g:=g) (c:=c) (xs:=xs) o
    let m:=count (b:=b) (X:=X)
    a.source.1.length=(b.points xs).length^2 ∧ a.trees[i.val].1.length=(b.points xs).length^2 ∧
    ∀ x y,ForestRead.read a.source.1 x y≤m ∧ ForestRead.read a.trees[i.val].1 x y≤m := by
  let f:=rowRecords (b:=b) (g:=g) (c:=c) (xs:=xs) o
  simp only [rowBank,ForestRead.bake,Vector.getElem_ofFn]
  rw [BFSStore_size _ _ (b.points_complete hv),BFSStore_size _ _ (b.points_complete hv),pow_two]
  exact ⟨rfl,rfl,fun x y=>⟨BFSCell_bound _ _ (b.points_complete hv) x y,BFSCell_bound _ _ (b.points_complete hv) x y⟩⟩
theorem all_tree_edge_fees (G:SimpleGraph X) (H:Represents g G) (hg:G.Connected)
    (hv:∀u,u∈xs) (hn:2≤Fintype.card X) (o:X) (ts:List (Result (b.Points (X:=X))))
    (F:ts=rowRecords (b:=b) (g:=g) (c:=c) (xs:=xs) o) (i:BankTree (b:=b) (X:=X)) (x y:b.Points (X:=X)):
    (resultEdge (member ts i.val) x y).2≤8*treeCap (count (b:=b) (X:=X)) := by
  subst ts
  let m:=count (b:=b) (X:=X)
  have hc:2≤m:=by change 2≤Fintype.card (X⊕b.Nodes);rw [Fintype.card_sum];omega
  have P:=forest_spec (.inl o) (every_augmented b _ G H c) (b.points_complete hv) (Hair.connected G c.1 hg) hc
  exact (resultEdge_cost _ x y).trans (Nat.mul_le_mul_left 8 (P.2.2 i.val i.isLt))
#print axioms baked_source
#print axioms baked_ordinal
#print axioms all_tree_edge_fees
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
