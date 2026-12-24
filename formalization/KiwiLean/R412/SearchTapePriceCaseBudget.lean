import KiwiLean.R412.SearchTapePaidReplay
import KiwiLean.R412.SearchTapePageReceiveBudget
import KiwiLean.R412.SearchTapeExpectedAttempt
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
local notation "X" => a.z.2.key.Points (X:=Fin a.n)
local notation "m" => a.w.numCols
local notation "Nn" => Shape.PreparedRow.levelCount (b:=a.z.2.key) («X»:=Fin a.n)
local notation "A" => cutBound Nn (@Fintype.card X (C).xFin)
local notation "books" => ((P).img.ordinals (P).keys).1
local notation "cart" => a.publishedCart p s M
local notation "dev" => a.publishedReport p s
local notation "S" => a.sweepSource

local notation "raw" => a.charge.1
attribute [local irreducible] Shape.PreparedRow.printedMatrix Shape.PreparedRow.listing Shape.PreparedRow.rawTables
  Shape.rowSteps Shape.ruledAt Shape.siteAt Fintype.card codeSheet Snapshot.ordinals cutBound outer
local notation "sh" b => a.boundSheet p s b
attribute [local irreducible] replayAtCode PageMeta.tryPositive PageMeta.storedSubmit PageMeta.receiveReal readSupplyRegisters
theorem positive_budget (placed:placementBook H a.z.2.key=some p) (bits:Word) (b:CoinField (C).words) (J:ℕ)
    (send:a.KeptSendFee p s placed bits b J):
    ((P).tryPositive raw (List.ofFn b) ((P).storedSubmit bits)).2≤a.positiveCap J:=by
  have cap:=a.paidReplay p s placed bits b J send
  obtain ⟨reg,ord,MM,recv⟩:=a.received_page_budget p s placed b
  rw [a.try_expected_eq p s placed bits (List.ofFn b) raw]
  dsimp only [positiveCap];rw [reg,MM]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left ord _) recv) cap) _) 8
#print axioms positive_budget
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
