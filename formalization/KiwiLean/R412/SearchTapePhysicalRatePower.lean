import KiwiLean.R412.SearchTapePhysicalRateNames
import KiwiLean.R412.SearchTapeFormulaGrowth
import KiwiLean.R412.SearchTapeGrowthFace

/-! Host-only polynomial taking *all* accepted page clocks, including
the far more numerous bad guesses. The signed-vector and coin widths
are the original parameters, not the number of possible tapes. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 350000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open BitWork FeeBounds ForestMeter BoardMeter Adaptive
variable {h k:ℕ}
set_option quotPrecheck false
local notation "A" => PriceCase h k
local notation "sz" => srcSize h k
theorem growDimension : Grow (fun a:A=>a.w.numCols):=growNames.1.mono fun a=>a.col.sized.ge.trans (Nat.le_add_right ..)
theorem growPhysicalWidths (M s:A→ℕ) (H:Grow M) (S:Grow s):
    Grow (fun a=>a.inputWidth (s a)) ∧ QueryCap.Grows sz (fun a=>a.priceBox (s a)) ∧
    QueryCap.Grows sz (fun a=>a.signedBox (s a)) ∧ QueryCap.Grows sz (fun a=>a.probeBox (M a) (s a)) ∧
    QueryCap.Grows sz (fun a=>a.boardBox (M a) (s a)):=by
  have K:Grow (fun a:A=>a.faceToll):=growFaceToll
  have N:Grow (fun a:A=>a.m):=growM
  have D:Grow (fun a:A=>a.d):=growD
  have rad:=(@growsRails h k).1
  have v:Growth (id:ℕ→ℕ) (fun n=>(n+2)^k):=((Growth.self _).add (Growth.const 2)).pow k
  have rank:Grow (fun a:A=>axisCountFee h a.n a.d):=(rail_bills_growth h _ v).2.2.2.2.pull (fun a:A=>a.n)
  have I:Grow (fun a=>a.inputWidth (s a)):=Growth.add (Growth.add growScalarBudget (Growth.succ S)) (Growth.const 1)
  have B:QueryCap.Grows sz (fun a=>a.priceBox (s a)):=⟨I,K⟩
  have L:QueryCap.Grows sz (fun a=>lamCap (M a) (a.priceBox (s a))):=by
    exact QueryCap.Grows.op (QueryCap.Grows.op (QueryCap.Grows.fixed _) (QueryCap.Grows.op (QueryCap.Grows.fixed _) (QueryCap.Grows.natIn H))) (QueryCap.Grows.op (QueryCap.Grows.fixed _) B)
  have U:Grow (fun a=>a.partSpace (M a) (s a)):=by
    exact (Growth.pow (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add rad growLabelCount) N) growDimension) H) I) K) (Growth.const 2)) stripExponent)
  have F:QueryCap.Grows sz (fun a=>a.probeBox (M a) (s a)):=by
    have d:=Growth.add U U
    have cw:Grow (fun a=>cellWidth (a.partSpace (M a) (s a)+a.partSpace (M a) (s a))):=(Growth.add (Growth.mul (Growth.const 3) (Growth.add d (Growth.const 1))) (Growth.const 2))
    have cf:Grow (fun a=>cellFee (a.partSpace (M a) (s a)+a.partSpace (M a) (s a))):=(Growth.add (Growth.add (Growth.add (g_qUnit d) (g_quotCap d)) (g_cmpCap d)) (Growth.const 5))
    exact ⟨U.add cw,(Growth.add (Growth.add (Growth.add (Growth.add (Growth.add U (Growth.mul (Growth.const 3) rank)) (Growth.const 5)) (Growth.add (Growth.add d cf) (Growth.const 4))) (Growth.mul (Growth.const 6) rank)) (Growth.const 7))⟩
  have signed:QueryCap.Grows sz (fun a=>a.signedBox (s a)):=⟨I,g_faceProbeFee growDimension K⟩
  exact ⟨I,B,signed,F,growsJoin (growsJoin (growsJoin F signed) L) B⟩

theorem growActualCart (N M s:A→ℕ) (GN:Grow N) (GM:Grow M) (GS:Grow s):Grow (fun a=>a.cartRate (N a) (M a) (s a)):=by
  have C:= (growPhysicalWidths M s GM GS).2.2.2.2
  let W:=fun a:A=>(a.boardBox (M a) (s a)).width
  let K:=fun a:A=>(a.boardBox (M a) (s a)).fee
  have n:Grow (fun a:A=>a.m):=growM
  have d:Grow (fun a:A=>a.d):=growD
  have b:Grow (fun a:A=>a.scalarBudget):=growScalarBudget
  have m:Grow (fun a:A=>a.w.numCols):=growDimension
  have L:Grow (fun a:A=>a.cache.labels.1.length):=growGround.2.1.mono (fun _=>Nat.le_add_right ..)
  have F:Grow (fun a:A=>a.boardTableCash):=
    (Growth.add (Growth.mul (Growth.add (Growth.mul (Growth.const 3) (Growth.pow n 2)) (Growth.const 1)) (Growth.add (Growth.mul (Growth.const 2) d) (Growth.const 3))) (Growth.const 4))
  have wd:Grow (fun a=>a.dynamicBoardWidth (M a) (s a)):= (arithmetic_growth (fun _=>Shape.boardShelf h) W K (Growth.const _) C.1 C.2).1
  have V:=board_cost_polynomial (fun a:A=>a.m) (fun _=>Shape.boardShelf h) (fun a=>a.boardTableCash) W K n (Growth.const _) F C.1 C.2
  have prof:Grow (fun a=>a.dynamicProfileCash (N a) (M a) (s a)):=by
    exact (Growth.add (Growth.add (Growth.add (Growth.mul (Growth.const 2) (Growth.add GN (Growth.const 1))) (Growth.const 1)) V.1) (Growth.const 4))
  have block:Grow (fun a=>a.dynamicBlockCash (N a) (M a) (s a)):=by
    exact (Growth.add (Growth.add (Growth.add (Growth.mul (Growth.const 2) (Growth.add GN (Growth.const 1))) (Growth.const 1)) V.2.1) (Growth.const 4))
  have cash:=QueryCap.Grows.natIn GM
  have e:Grow (fun a:A=>a.equalityCash):=(Growth.add (Growth.add (Growth.mul (Growth.const 2) (Growth.add (Growth.add (Growth.const 1) (Growth.mul n (Growth.add d (Growth.const 4)))) (Growth.const 3))) (Growth.add (Growth.mul (Growth.const 2) n) (Growth.const 2))) (Growth.const 4))
  have su:Grow (fun a:A=>a.supportCash):=(Growth.add (Growth.mul (Growth.add (Growth.mul (Growth.const 3) (Growth.mul L n)) (Growth.const 1)) (Growth.add d (Growth.const 1))) (Growth.const 3))
  have al:Grow (fun a:A=>a.alphaCash (N a)):=(Growth.add (Growth.add (Growth.add (Growth.add (Growth.mul (Growth.const 3) GN) (Growth.const 6)) (Growth.add (Growth.mul (Growth.const 3) GN) (Growth.const 6))) (Growth.add (Growth.add (Growth.const 1) (Growth.mul m (Growth.add d (Growth.const 4)))) (Growth.const 3))) (Growth.const 4))
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.const 3) e) su) al) b) cash.1) cash.2) wd) prof) block)
#print axioms growPhysicalWidths
#print axioms growActualCart
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
