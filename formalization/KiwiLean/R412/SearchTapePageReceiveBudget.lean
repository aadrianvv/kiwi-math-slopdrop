import KiwiLean.R412.SearchTapePriceCaseBudgetGrowth
import KiwiLean.R412.SearchTapePositiveRunner
import KiwiLean.R412.SearchMetadataSubmittedDraw
import KiwiLean.R412.SearchTapeReachedDimensions
/-! Bind the full real per-record budget. A publisher bound is required
only on the actual finite reports that were concretely computed: no
bound on discarded or hypothetical LP points is assumed. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Adaptive.ExactLP Markers Stretch.Cone.Run Stretch Spread BitWork Bump Bump.Exact PrivateGrid Perturbation.Exact
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (s:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
set_option quotPrecheck false
local notation "C" => (a.w.toCode p s a.o List.mem_finRange)
local notation "P" => (a.expectedPage H s p)
local notation "M" => (4096*(C).j)
local notation "A" => (cutBound (C).N (Fintype.card (C).X))
local notation "books" => ((P).img.ordinals (P).keys).1
local notation "cart" => a.publishedCart p s M
local notation "dev" => a.publishedReport p s
local notation "S" => a.sweepSource

local notation "raw" => a.charge.1
local notation "sh" b => codeSheet C (P).img.points (books).es.data (List.ofFn b)
theorem received_page_budget (placed:placementBook H a.z.2.key=some p) (b:CoinField (C).words):
    let fee:=registerFee S
    (readSupplyRegisters P).2=fee ∧ ((P).img.ordinals (P).keys).2≤a.ordinalBuildBudget ∧
      (P).regs.M=a.sourceReg .M ∧ ((P).receiveReal (List.ofFn b)).2≤a.receiveCap:=by
  dsimp only
  let fee:=registerFee S
  have receipt:=a.expectedRegisters p s placed
  have eq: (P).source=S:=receipt.src.trans (a.sweep_code p s).symm
  have reg:(readSupplyRegisters P).2=fee:=(readSupply_fee P).trans (congrArg registerFee eq)
  have ord:((P).img.ordinals (P).keys).2≤a.ordinalBuildBudget:=a.ordinal_setup_fee p s
  obtain ⟨_,_,px,_,_,ex⟩:=a.priceSizes p s
  obtain ⟨lv,_,_,_,mass,_,rounds,tries,count,_⟩:=a.priceRegisters p s
  have N:(P).img.degreeMax=(S).levels:=(a.pageDims p s).1.trans lv.symm
  have R:(P).regs.outer=a.sourceReg .R:=receipt.rounds.trans ((congrArg (outer (C).m) receipt.cut).trans rounds.symm)
  have MM:(P).regs.M=a.sourceReg .M:=receipt.width.trans mass.symm
  have T:(P).regs.attempts=a.sourceReg .T:=receipt.inner.trans tries.symm
  have tt:(P).regs.paintTries=a.sourceReg .t:=receipt.paint.trans count.symm
  have Rec:=(P).receiveReal_fee (List.ofFn b)
  rw [px,ex,N,R,MM,T,tt,eq,reg] at Rec
  have recv:((P).receiveReal (List.ofFn b)).2≤a.receiveCap:=Rec.trans
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left ord _) _) 6)
  exact ⟨reg,ord,MM,recv⟩
#print axioms received_page_budget
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
