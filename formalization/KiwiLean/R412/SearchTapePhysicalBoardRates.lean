import KiwiLean.R412.SearchTapePhysicalProbes
import KiwiLean.R412.SearchMetadataClockBinding

/-! Common physical board fee for any admissible LP vector, regardless
of a candidate's geometry or the random choices selected later. Both
branches are bounded directly from real saved rows and rational words. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
namespace KiwiLean.R412.BitWork.QueryCap
theorem capLeft {a b:QueryCap} {x:QRead} (A:a.Holds x):(a.join b).Holds x:=A.enlarge (Nat.le_add_right ..) (Nat.le_add_right ..)
theorem capRight {a b:QueryCap} {x:QRead} (B:b.Holds x):(a.join b).Holds x:=B.enlarge (Nat.le_add_left ..) (Nat.le_add_left ..)
end KiwiLean.R412.BitWork.QueryCap
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork Bump.Exact ForestMeter BoardMeter
variable {h k:ℕ} (a:PriceCase h k)
def priceBox (s:ℕ):QueryCap:=⟨a.inputWidth s,a.faceToll⟩
def boardBox (M s:ℕ):QueryCap:=
  (((a.probeBox M s).join (a.signedBox s)).join (lamCap M (a.priceBox s))).join (a.priceBox s)
def boardTableCash := (3*a.m^2+1)*(2*a.d+3)+4
def dynamicBoardWidth (M s:ℕ):=boardWidth (Shape.boardShelf h) (a.boardBox M s).width
def dynamicProfileCash (N M s:ℕ):=clippedBill N (a.boardTableCash+routeFee (Shape.boardShelf h)
    (a.boardBox M s).width (a.boardBox M s).fee+3)
def dynamicBlockCash (N M s:ℕ):=clippedBill N (blockBill a.m (Shape.boardShelf h) a.boardTableCash
    (a.boardBox M s).width (a.boardBox M s).fee)
variable {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} (p:Placement H a.z.2.key) (scr:a.z.2.key.Script)
local notation "S" => (a.currentImage p scr).1
local notation "F" => (a.publishedFace p scr)
local notation "N" => Shape.PreparedRow.levelCount (b:=a.z.2.key) (X:=Fin a.n)
local notation "X" => a.z.2.key.Points (X:=Fin a.n)
variable [Nonempty a.z.2.key.Cells]
theorem genuine_board_bills (M s:ℕ) (y:TapeRow a.w.numCols) (ok:y.ok) (short:Coeffs y s)
    (j:ℕ) (x z:X):
    let c:=a.publishedCart p scr M
    (c.profile y j x z).1.width≤a.dynamicBoardWidth M s ∧
    (c.profile y j x z).2≤a.dynamicProfileCash N M s ∧
    (c.blocked y j x).2≤a.dynamicBlockCash N M s:=by
  intro c
  let B:=a.boardBox M s;let r:=savedCount S.axes S.width;let d:=F.paidMetric r M y
  let g:=a.z.2.key.boardDeckRead S.board S.width
  have G:=snapshot_board a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
  have R:=a.publishedFace_charges p scr y (s+1) (fun i=>(ok i).2 _ (short i).within)
  have bd:(a.priceBox s).Holds F.bound:=⟨(a.publishedFace_reads p scr y).bound.1,R.bound⟩
  have bo:B.Holds F.bound:=bd.capRight
  have lam:B.Holds (lambdaWord M F.bound):=(lambda_fits M bd).capRight.capLeft
  have H (i:Fin (N+1)) (e:a.z.2.key.Cells) (v w:X):B.Holds (d i e v w):=
    (a.genuine_probe_bills p scr M s y ok short i e false v w).2.2.capLeft.capLeft.capLeft
  have A (i:Fin (N+1)) (e:a.z.2.key.Cells) (v w:X):B.Holds (F.rawDistance y i e v w):=
    (a.genuine_probe_bills p scr M s y ok short i e false v w).1.capRight.capLeft.capLeft
  have Z:=profileHot_fee g d F.bound (Shape.boardShelf h) a.boardTableCash B.width B.fee G.2 x z j H bo.2.1 bo.2.2
  exact ⟨Z.2.1,Z.2.2,blockedHot_fee g S.points (F.rawDistance y) (lambdaWord M F.bound)
    (Shape.boardShelf h) a.boardTableCash B.width B.fee G.2 x j A lam.2.1 lam.2.2⟩

#print axioms genuine_board_bills
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
