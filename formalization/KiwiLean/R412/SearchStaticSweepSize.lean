import KiwiLean.R412.SearchStaticSweepData
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter Adaptive
variable {h k:ℕ}
private theorem edgeCount (b:Shape h) : Fintype.card b.Cells≤shelfAxes h := by
  have K:=Finset.le_sup (f:=fun a:Shape h=>a.standardWords.edges.length) (Finset.mem_univ b)
  simpa only [shelfAxes,Shape.standardWords,Finset.length_toList,Finset.card_univ] using K
theorem PriceCase.sweepSource_size : PriceCase.Grow (fun a:PriceCase h k=>a.sweepSource.size) := by
  have E:PriceCase.Grow (fun a:PriceCase h k=>Fintype.card a.z.2.key.Cells):=(VisitGrowth.const (shelfAxes h)).mono fun a=>edgeCount a.z.2.key
  have M:PriceCase.Grow (fun a:PriceCase h k=>a.w.numCols):=PriceCase.growNames.1.mono fun a=>a.col.sized.ge.trans (Nat.le_add_right ..)
  exact @sweepHead_growth (PriceCase h k) (PriceCase.srcSize h k) (fun a=>a.m) (fun a=>Fintype.card a.z.2.key.Cells) (fun a=>a.w.numCols)
    (fun a=>a.preflightHead) PriceCase.growM E M PriceCase.preflightHead_growth
#print axioms PriceCase.sweepSource_size
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
