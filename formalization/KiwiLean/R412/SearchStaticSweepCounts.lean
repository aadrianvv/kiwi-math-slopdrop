import KiwiLean.R412.SearchStaticSweepData
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 550000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Stretch.Cone.Run Stretch
variable {X V E:Type} [Fintype X] [DecidableEq X] {H:Diagram V E} {h D:ℕ} {b:Shape h}
  {g:Adj X} {xs:List X} {c:b.Clues X} (w:b.PreparedRow g xs c D)
theorem chart_counts (p:Placement H b) (s:b.Script) [Nonempty b.Cells] (o:X) (hx:∀x,x∈xs):
    let C:=w.toCode p s o hx
    count (b:=b) (X:=X)=@Fintype.card C.X C.xFin ∧ Fintype.card b.Cells=@Fintype.card C.E C.eFin ∧ w.numCols=C.m := by
  let C:=w.toCode p s o hx
  have px:b.Points (X:=X)=C.X:=rfl
  have pe:b.Cells=C.E:=rfl
  exact ⟨@Fintype.card_congr (b.Points (X:=X)) C.X _ C.xFin (Equiv.cast px),
    @Fintype.card_congr b.Cells C.E _ C.eFin (Equiv.cast pe),rfl⟩
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter Adaptive
variable {h k:ℕ} {V E:Type} {H:Diagram V E}
attribute [local irreducible] Shape.PreparedRow.toCode formalSweep sweepHead
theorem PriceCase.sweep_code (a:PriceCase h k) (p:Placement H a.z.2.key) (s:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]:
    a.sweepSource=formalSweep (a.w.toCode p s a.o List.mem_finRange) := by
  let C:=a.w.toCode p s a.o List.mem_finRange
  have S:=a.w.chart_counts p s a.o List.mem_finRange
  exact compareSweep C a.m (Fintype.card a.z.2.key.Cells) a.w.numCols a.preflightHead.1
    (a.size_m.trans S.1) S.2.1 S.2.2 (a.preflightHead_actual p s)
#print axioms PriceCase.sweep_code
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
