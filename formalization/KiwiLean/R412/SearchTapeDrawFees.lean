import KiwiLean.R412.SearchTapeReachedFees
import KiwiLean.R412.SearchTapePaintTrueReads
import KiwiLean.R412.SearchTapePaintShape
import KiwiLean.R412.SearchTapeDrawReads
/-! Raw readers for the literal paint and shift from the optimizer's
shared input word. The signed grid address is not free, and no
abstract uniform row/mass data are supplied by the caller. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Adaptive.ExactLP Markers Stretch.Cone.Run Stretch Spread BitWork Bump Bump.Exact PrivateGrid Perturbation.Exact ForestMeter
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (s:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
set_option quotPrecheck false
local notation "C" => (a.w.toCode p s a.o List.mem_finRange)
local notation "P" => (a.expectedPage H s p)
local notation "M" => (4096*(C).j)
local notation "A" => (cutBound (C).N (@Fintype.card (C).X (C).xFin))
local notation "books" => ((P).img.ordinals (P).keys).1
local notation "cart" => a.publishedCart p s M
local notation "dev" => a.publishedReport p s
local notation "S" => a.sweepSource

local notation "raw" => a.charge.1
attribute [local irreducible] Fintype.card Snapshot.ordinals cutBound outer
local notation "sh" b => a.boundSheet p s b
theorem reachedPaint (b:CoinField (C).words)
    (q:ActiveRecord (TapeStage (C).X M) (C).m) (live:((cart).attempt (C).positive (C).bits A raw (sh b)).1=some (some q))
    (st:TapeStage (C).X M) (kept:q.2=some st):
    let r:=((dev).reportSheet M (C).l q.1 st).1
    let pp:=checkedPaint (C).positive (cart).xs (cart).root (cart).eq ((cart).tag M) (fun j v i x=>(sh b).paintWord (cart).eq (j,v,i,x)) (r.distance (dev).eq)
    pp.2≤a.savedPaintFee ∧ ∀rs,pp.1=some (some rs) → rs.length=(C).l+4 ∧
      ∀i∈rs,i.2.names.length≤M*a.m ∧ i.2.pads.length≤a.m:=by
  let r:=((dev).reportSheet M (C).l q.1 st).1
  let proof:=a.reachedFees p s b q live st kept
  exact a.pricePaintReads p s b r proof.2.1
#print axioms reachedPaint
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
