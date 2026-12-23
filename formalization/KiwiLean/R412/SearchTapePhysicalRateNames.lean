import KiwiLean.R412.SearchTapeCapsCommon
import KiwiLean.R412.SearchMetadataFaceCharges
import KiwiLean.R412.SearchMetadataRailFees
import KiwiLean.R412.SearchMetadataBoardHotFees

/-! Numerical sizes of the installed face/board/clock. No solver or selected feasible trajectory is imported. -/
set_option autoImplicit false
set_option synthInstance.maxSize 6144
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork Bump.Exact ForestMeter BoardMeter
variable {h k:ℕ} (a:PriceCase h k)
def inputWidth (s:ℕ):=a.scalarBudget+(s+1)+1
def partSpace (M s:ℕ):=(allAxesCap h a.n+a.p.labels.length+a.m+a.w.numCols+M+a.inputWidth s+a.faceToll+2)^stripExponent
def probeBox (M s:ℕ):=allStripCap (a.partSpace M s) (axisCountFee h a.n a.d)
def signedBox (s:ℕ):QueryCap:=⟨a.inputWidth s,faceProbeFee a.w.numCols a.faceToll⟩
def priceBox (s:ℕ):QueryCap:=⟨a.inputWidth s,a.faceToll⟩
def boardBox (M s:ℕ):QueryCap:=
  (((a.probeBox M s).join (a.signedBox s)).join (lamCap M (a.priceBox s))).join (a.priceBox s)
def boardTableCash := (3*a.m^2+1)*(2*a.d+3)+4
def dynamicBoardWidth (M s:ℕ):=boardWidth (Shape.boardShelf h) (a.boardBox M s).width
def dynamicProfileCash (N M s:ℕ):=clippedBill N (a.boardTableCash+routeFee (Shape.boardShelf h)
    (a.boardBox M s).width (a.boardBox M s).fee+3)
def dynamicBlockCash (N M s:ℕ):=clippedBill N (blockBill a.m (Shape.boardShelf h) a.boardTableCash
    (a.boardBox M s).width (a.boardBox M s).fee)
def equalityCash:=2*(1+a.m*(a.d+4)+3)+(2*a.m+2)+4
def supportCash:=(3*(a.cache.labels.1.length*a.m)+1)*(a.d+1)+3
def alphaCash (N:ℕ):=(3*N+6)+(3*N+6)+(1+a.w.numCols*(a.d+4)+3)+4
def cartRate (N M s:ℕ):=3+a.equalityCash+a.supportCash+a.alphaCash N+a.scalarBudget+
  (QueryCap.nat M).width+(QueryCap.nat M).fee+a.dynamicBoardWidth M s+a.dynamicProfileCash N M s+a.dynamicBlockCash N M s
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
