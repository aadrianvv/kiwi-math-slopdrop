import KiwiLean.R412.SearchStaticWidthFormula
import KiwiLean.R412.SearchStaticFilledAllowance
import KiwiLean.R412.SearchStaticSourceBudgets
import KiwiLean.R412.SearchStaticAcceptedLP

/-! ## SearchStaticPriceWire -/
section
/-! Bind the metered generic rational emitter to actual source rows,
including the genuine occurrence list, geometry, scales and dense width. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 85000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.SparseMeter
variable {X I E L:Type} {n:E→ℕ} {u v:ℕ} {p:Ports X I E L n}
theorem Caps.raise (Q:Caps p u) (H:u≤v) : Caps p v :=
  ⟨fun x y=>(Q.graph x y).trans H,fun e x y=>(Q.paired e x y).trans H,fun e x y=>(Q.tied e x y).trans H,
    fun e x y=>(Q.ordered e x y).trans H,fun e a=>(Q.live e a).trans H,fun e j=>(Q.site e j).trans H,
    fun x y l=>(Q.route x y l).trans H,fun x y l hl=>⟨((Q.pieces x y l hl).1.trans H),((Q.pieces x y l hl).2.trans H)⟩,
    Q.labels.trans H,fun i=>(Q.anchor i).trans H⟩
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.SparseMeter
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter SparseMeter BitWork
variable {h k:ℕ}
def wireBound (a:PriceCase h k) :=
  widthQuote a.col.seq.1.length a.d (Shape.PreparedRow.observerToll a.inputBound)
    (a.denSeeds.1.K.length+a.denSeeds.1.den.length+a.denSeeds.1.len.length+a.denSeeds.2) a.scaleBound
def numericOutput (a:PriceCase h k) := rawRows a.p (a.col.address a.w a.d)
  a.denSeeds.1.K a.denSeeds.1.den a.denSeeds.1.len (scaleRead a.scales.1) a.visits.seq.1
def wireAllowance (a:PriceCase h k) := wholeWireBill a.w.numCols
  (Shape.PreparedRow.levelCount (b:=a.z.2.key) (X:=Fin a.n)) a.wireBound a.visits.seq.1.length
theorem growWidth : Grow (fun a:PriceCase h k=>a.wireBound) := by
  have B:Grow (fun a:PriceCase h k=>a.col.seq.1.length):=growNames.1.mono
    (fun a=>Nat.le_add_right a.col.seq.1.length a.col.seq.2)
  exact widthQuote_grows B growD growObs growSeeds growScales
theorem growAllowance : Grow (fun a:PriceCase h k=>a.wireAllowance) := by
  have M:Grow (fun a:PriceCase h k=>a.w.numCols):=growNames.1.mono (fun a=>a.col.sized.ge.trans (Nat.le_add_right a.col.seq.1.length a.col.seq.2))
  have V:Grow (fun a:PriceCase h k=>a.visits.seq.1.length):=growNames.2.mono (fun a=>Nat.le_add_right a.visits.seq.1.length a.visits.seq.2)
  have L:Grow (fun a:PriceCase h k=>Shape.PreparedRow.levelCount (b:=a.z.2.key) (X:=Fin a.n)):=growD.mono (fun a=>by
    exact (Nat.le_succ _).trans (a.q.levelsHit.symm.le.trans a.caps.level.1))
  exact wholeWire_growth _ _ _ _ M L growWidth V
#print axioms growAllowance
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
end
