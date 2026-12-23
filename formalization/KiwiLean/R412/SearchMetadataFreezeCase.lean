import KiwiLean.R412.SearchMetadataPhysicalRails
import KiwiLean.R412.SearchMetadataChartFields
import KiwiLean.R412.SearchMetadataBoardDeck
import KiwiLean.R412.SearchMetadataLabelDeck
import KiwiLean.R412.SearchStaticSourceBudgets
/-! Genuine costs of the cached metadata on an arbitrary raw row. The
stochastic trial, LP solution, host embedding, and successful chart
hypotheses are all absent. The stored site is paid for, not equated in
cost with the mathematically equal recomputed site. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 550000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread ForestMeter SparseMeter BitWork
variable {h k:ℕ} (a:PriceCase h k)
abbrev savedRails := buildAxisRows a.rows a.o a.z a.t a.base a.d
abbrev savedR := savedRad a.savedRails.1 a.d
abbrev savedM (i:a.w.Pins) := savedSite a.savedRails.1 (.inl a.o) a.d i.1 i.2.val
abbrev buildingDD := distanceCash h a.z.2.key.level.val a.z.1.val
abbrev buildingRange := rangeCash h a.buildingDD
abbrev buildingThreshold := unaryMul 20000 a.buildingDD.1
abbrev frozenGuard := a.z.2.key.guardDesk a.cache.edges.1 a.cache.points.1 a.savedR
  (readTagAt a.z.2.key a.t a.base) a.cache.rays.1 a.buildingThreshold.1 a.d
abbrev frozenBoard := a.z.2.key.boardDeck a.o a.z.2.key.boardBook (readTagAt a.z.2.key a.t a.base)
  a.savedR a.buildingThreshold.1 a.d a.cache.points.1
abbrev buildLabels := makeLabels a.cache.labels.1 a.cache.points.1
  (a.w.metadataMember a.desk.1.src a.savedM a.d a.buildingRange)
  (a.w.metadataPoint a.desk.1.src a.desk.1.trees a.savedM a.d a.buildingRange) a.d
def markBudget (a:PriceCase h k):=axisSiteFee h a.n a.d
def labelAllowance (a:PriceCase h k):=
  let r:=a.inputBound;let m:=a.markBudget
  let q:=Shape.PreparedRow.bankQueryFee r a.d r;let eq:=equalBill r q
  (m+q+(2*r+1)+r+4)+(m+r+(eq+(r*(eq+q+(2*r+1)+4+2)+1)+3)+r+4)
theorem frozenMark_pay (i:a.w.Pins) : (a.savedM i).2≤a.markBudget := by
  obtain ⟨_,_,_,_,_,_,_,F⟩:=savedFees a.rows a.o a.z a.cells a.row a.t a.base a.tags a.d i.1 (.inl a.o)
  apply F
  rw [savedCount_exact a.rows a.o a.z a.t a.base a.w a.colour]
  exact Nat.le_of_lt_succ i.2.isLt
theorem labelBill_real : a.buildLabels.2≤labelBuildBill a.cache.labels.1.length a.m a.labelAllowance a.d := by
  let r:=a.inputBound;let m:=a.markBudget
  let q:=Shape.PreparedRow.bankQueryFee r a.d r;let eq:=equalBill r q
  let v:=a.desk.1;let RR:=a.buildingRange
  have H:=a.trueCap
  have S:RR.2≤r:=H.range
  apply makeLabels_cost
  · intro i
    apply (a.w.metadataMember_work v.src a.savedM a.d r r m RR H.srcLen H.srcRead a.frozenMark_pay i).trans
    calc
      _ ≤ m+q+(2*r+1)+r+4 := by gcongr
      _ ≤ _ := Nat.le_add_right ..
  · intro i x
    apply (a.w.metadataPoint_work v.src v.trees a.savedM a.d r r m r RR H.srcLen H.treeLen H.srcRead H.treeRead
      a.frozenMark_pay H.treeFee i x).trans
    have U:(a.z.2.key.points (List.finRange a.n)).length≤r:=H.points
    calc
      _ ≤ m+r+(eq+(r*(eq+q+(2*r+1)+4+2)+1)+3)+r+4 := by gcongr
      _ ≤ _ := Nat.le_add_left ..
theorem railPrimitive : (∀e x,(a.savedR e x).1.cap≤allAxesCap h a.n) ∧
    ∀e x,(a.savedR e x).2≤axisRadFee h a.n a.d :=
  ⟨fun e x=>(savedFees a.rows a.o a.z a.cells a.row a.t a.base a.tags a.d e x).1,
   fun e x=>(savedFees a.rows a.o a.z a.cells a.row a.t a.base a.tags a.d e x).2.1⟩
theorem guardBill_real : a.frozenGuard.2≤Shape.guardBill a.cache.edges.1.length a.m a.cache.rays.1.length
    a.buildingThreshold.1 a.d (allAxesCap h a.n) (axisRadFee h a.n a.d) a.inputBound :=
  a.z.2.key.guardDesk_fee _ _ _ _ _ _ _ _ _ _ a.railPrimitive.1 a.railPrimitive.2 a.trueCap.colour
theorem boardBill_real : a.frozenBoard.2≤ForestMeter.crossCost a.m a.m*(a.d+1)+
    (1+a.m^2*(Shape.emitBill (Shape.boardShelf h) a.d a.buildingThreshold.1 (allAxesCap h a.n)
      (axisRadFee h a.n a.d) a.inputBound+4))+4 :=
  a.z.2.key.boardDeck_fee _ _ _ _ _ _ _ _ _ a.trueCap.colour a.railPrimitive.1 a.railPrimitive.2
#print axioms labelBill_real
#print axioms guardBill_real
#print axioms boardBill_real
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
