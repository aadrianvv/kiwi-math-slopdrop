import KiwiLean.R412.SearchStaticSourceBudgets
import KiwiLean.R412.SearchStaticAcceptedLP
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 65000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Markers Stretch.Cone.Run Stretch StaticMeter ForestMeter SparseMeter BitWork
variable {h n D:ℕ} {b:Shape h} {g:Adj (Fin n)} {c:b.Clues (Fin n)} (w:b.PreparedRow g (List.finRange n) c D)
theorem systemView_printed (o:Fin n) :
    let J:=w.listing b.standardPrint List.mem_finRange
    let P:=w.printedMatrix b.standardPrint List.mem_finRange o
    w.sourceSystemView o=J.visit.map (fun i=>(P.rhs i,(List.finRange w.numCols).map (fun j=>P.row i j))) := rfl
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter SparseMeter BitWork
variable {h k:ℕ}
attribute [local irreducible] Shape.PreparedRow.printedMatrix Shape.PreparedRow.sourceSystemView Shape.PreparedRow.decodedWords acceptedLP
theorem actual_words (a:PriceCase h k) : let J:=a.w.listing a.z.2.key.standardPrint List.mem_finRange
    let P:=a.w.printedMatrix a.z.2.key.standardPrint List.mem_finRange a.o
    Shape.PreparedRow.decodedWords a.charge.1=J.visit.map (fun i=>(P.rhs i,(List.finRange a.w.numCols).map (fun j=>P.row i j))) :=
  (acceptedLP_actual a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps a.hits a.G a.graph a.conn a.two a.trees).trans
    (a.w.systemView_printed a.o)
#print axioms actual_words
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
