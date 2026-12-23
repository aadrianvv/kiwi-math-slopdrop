import KiwiLean.R412.SearchStaticWireParameters
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 65000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter SparseMeter BitWork
variable {h k:ℕ}
theorem wire_priced (a:PriceCase h k) :
    a.numericOutput.2≤a.wireAllowance ∧ ∀l∈a.numericOutput.1,l.cells.length≤a.w.numCols ∧ l.Fits (1+8*a.wireBound) := by
  let W:=a.wireBound
  have cap:=widthParts a.col.seq.1.length a.d (Shape.PreparedRow.observerToll a.inputBound)
    a.denSeeds.1.K.length a.denSeeds.1.den.length a.denSeeds.1.len.length a.denSeeds.2 a.scaleBound
  let J:=(a.w.listing a.z.2.key.standardPrint List.mem_finRange).column.toEmbedding
  apply rawRows_bound a.p (a.col.address a.w a.d) a.st a.truePorts J (a.w.address_read a.col a.d)
    a.denSeeds.1.K a.denSeeds.1.den a.denSeeds.1.len (scaleRead a.scales.1) a.visits.seq.1 W
    cap.base ((Nat.add_le_add_right a.col.sized.ge 3).trans cap.cols) (a.obsCaps.raise cap.obs)
    (fun i=>(a.w.address_fee a.col a.d i).trans cap.addr) cap.Ksize cap.denSize cap.lenSize
  intro j
  have Q:=a.scales_small.2 j
  exact ⟨(Nat.le_add_right _ _).trans (Q.trans cap.scale),(Nat.le_add_left _ _).trans (Q.trans cap.scale)⟩
#print axioms wire_priced
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
