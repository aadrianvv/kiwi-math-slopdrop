import KiwiLean.R412.SearchForestActualDeck
import KiwiLean.R412.SearchForestIndexedRead

/-! No oracle is needed even to pair raw owner records with semantic clues:
reading the emitted deck in order gives exactly the existing search's owner
word order, with the right actual forest for *each* entry simultaneously. -/
set_option autoImplicit false
open SimpleGraph
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
open Stretch.Cone.Run Stretch
theorem streamed_owner_forest_rows {h:ℕ} {X:Type} [Fintype X] [DecidableEq X] (b:Shape h)
    (rows:List ((X×X)×Bool)) (xs:List X) (o:X) (G:SimpleGraph X) (u v:b.Seams→X)
    (hv:∀x,x∈xs) (hx:xs.Nodup) (hr:rows.length≤Fintype.card X^2)
    (H:Represents (edgeVal (rowEdge rows)) G) (hg:G.Connected) (hn:2≤Fintype.card X) :
    (compileShapeForests b rows xs o).1.map (fun p=>(pegFun o p.1,p.2)) =
    (words o xs ((Executable.stock h).nodes b)).map (fun f=>(f,
      Shape.PreparedRow.rowRecords (b:=b) (c:=(f,u,v)) (g:=edgeVal (rowEdge rows)) (xs:=xs) o)) := by
  obtain ⟨_,hk⟩:=all_physical_row_forests h
  rw [←writtenWords_read o xs ((Executable.stock h).nodes b)]
  simp only [compileShapeForests,wholeList_val,List.map_map]
  apply List.map_congr_left
  intro p hp
  exact Prod.ext rfl (hk b rows xs o G p u v hp hv hx hr H hg hn).1

theorem streamed_shape_forest_rows {h:ℕ} {X:Type} [Fintype X] [DecidableEq X]
    (rows:List ((X×X)×Bool)) (xs:List X) (o:X) :
    (compileForestDeck h rows xs o).1=
      (Executable.stock h).shape.map (fun b=>⟨b,(compileShapeForests b rows xs o).1⟩) :=
  sectionDeck_val ..
#print axioms streamed_owner_forest_rows
#print axioms streamed_shape_forest_rows
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter

