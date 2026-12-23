import KiwiLean.R412.SearchTapeCapsCommon
import KiwiLean.R412.SearchMetadataFaceCharges
import KiwiLean.R412.SearchMetadataRailFees

/-! No runtime knowledge of a prepared row is required: the quantitative
bounds below are proved for the actual saved strip/LP arrays at all
finitely addressed real, and also geometrically wrong, candidate pages. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork Bump.Exact ForestMeter
variable {h k:ℕ} (a:PriceCase h k)
def inputWidth (s:ℕ):=a.scalarBudget+(s+1)+1
def partSpace (M s:ℕ):=(allAxesCap h a.n+a.p.labels.length+a.m+a.w.numCols+M+a.inputWidth s+a.faceToll+2)^stripExponent
def probeBox (M s:ℕ):=allStripCap (a.partSpace M s) (axisCountFee h a.n a.d)
def signedBox (s:ℕ):QueryCap:=⟨a.inputWidth s,faceProbeFee a.w.numCols a.faceToll⟩
variable {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} (p:Placement H a.z.2.key) (scr:a.z.2.key.Script)
local notation "S" => (a.currentImage p scr).1
local notation "F" => (a.publishedFace p scr)
local notation "R" => a.z.2.key.rowSteps (edgeVal (rowEdge a.rows)) (clues a.o a.z.2) a.z.1.val a.w.tag
local notation "N" => Shape.PreparedRow.levelCount (b:=a.z.2.key) (X:=Fin a.n)
local notation "X" => a.z.2.key.Points (X:=Fin a.n)
local notation "T" => (a.w.toCode p scr a.o List.mem_finRange).scales
variable [Nonempty a.z.2.key.Cells]
theorem genuine_probe_bills (M s:ℕ) (y:TapeRow a.w.numCols) (ok:y.ok) (short:Coeffs y s)
    (j:Fin (N+1)) (e:a.z.2.key.Cells) (u:Bool) (x z:X):
    (a.signedBox s).Holds (F.rawDistance y j e x z) ∧
    (a.probeBox M s).Holds (F.paidPart (savedCount S.axes S.width) M y j e u x) ∧
    (a.probeBox M s).Holds (F.paidMetric (savedCount S.axes S.width) M y j e x z):=by
  let r:=savedCount S.axes S.width
  have C:=a.publishedFace_charges p scr y (s+1) (fun i=>(ok i).2 _ (short i).within)
  have L (e:a.z.2.key.Cells):R e≤allAxesCap h a.n ∧ (r e).2≤axisCountFee h a.n a.d:=by
    have B:=savedFees a.rows a.o a.z a.cells a.row a.t a.base a.tags a.d e (.inl a.o)
    have E:(r e).1=R e:=congrFun (a.pageDims p scr).2.2 e
    exact ⟨E ▸ B.2.2.1,B.2.2.2.1⟩
  have names:S.labels.active=a.p.labels:=(snapshot_labels a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
    a.G a.graph a.conn a.two a.trees).1.trans a.truePorts.labels.symm
  have ids (e:a.z.2.key.Cells):(F.labels e).length≤a.p.labels.length:=by change S.labels.active.length≤_;rw [names]
  exact uniform_strip_bills F T r M y ok (a.publishedFace_reads p scr y) (a.inputWidth s) a.faceToll
    (allAxesCap h a.n) a.p.labels.length (axisCountFee h a.n a.d) C L ids j e u x z

#print axioms genuine_probe_bills
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
