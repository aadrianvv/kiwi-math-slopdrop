import KiwiLean.R412.SearchTapePhysicalPostGame
import KiwiLean.R412.SearchMetadataProofApplication
import KiwiLean.R412.SearchTapeReachedDimensions
import KiwiLean.R412.SearchTapeWireLimits
/-! Every cap here is proved for the actually retained point and
stage on the same flat coin record, even on a false host guess. -/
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
local notation "X" => a.z.2.key.Points (X:=Fin a.n)
local notation "EE" => a.z.2.key.Cells
local notation "m" => a.w.numCols
local notation "N" => Shape.PreparedRow.levelCount (b:=a.z.2.key) («X»:=Fin a.n)
local notation "A" => cutBound N (@Fintype.card X (C).xFin)
local notation "books" => ((P).img.ordinals (P).keys).1
local notation "cart" => a.publishedCart p s M
local notation "dev" => a.publishedReport p s
local notation "S" => a.sweepSource

local notation "raw" => a.charge.1
attribute [local irreducible] Shape.PreparedRow.printedMatrix Shape.PreparedRow.listing Shape.PreparedRow.rawTables
  Shape.rowSteps Shape.ruledAt Shape.siteAt Fintype.card codeSheet Snapshot.ordinals cutBound outer
local notation "sh" b => a.boundSheet p s b

theorem capFromClocked (v:TapeRow m) (st:TapeStage X M) (record:a.ClockedReceipt p s a.charge.1.length v st):
    a.WireLimits a.m a.m (S).edges a.p.labels.length (S).levels (a.sourceReg .M) (S).paint a.yWidth
      ((dev).reportSheet M (C).l v st) (cart).eq (dev).edge:=by
  obtain ⟨len,xs,_,names,es,_⟩:=a.priceSizes p s
  obtain ⟨lev,paint,_,_,mass,_,_,_,_,yy⟩:=a.priceRegisters p s
  have depth:(S).levels=N:=lev
  let out:=(dev).reportSheet M (C).l v st
  have source:a.WireLimits (cart).xs.length (dev).xs.length (dev).es.length (cart).names.length N M (C).l
      (a.lpWidth a.charge.1.length) out (cart).eq (dev).edge:=record.2
  let move:=@wireMove h k a X EE (cart).xs.length (dev).xs.length (dev).es.length (cart).names.length N M (C).l (a.lpWidth a.charge.1.length)
    a.m a.m (S).edges a.p.labels.length (S).levels (a.sourceReg .M) (S).paint a.yWidth out (cart).eq (dev).edge
  exact metadataApp% move [len,xs,es,names,depth.symm,mass.symm,paint.symm,yy.symm,source]
#print axioms capFromClocked
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
