import KiwiLean.R412.SearchTapeExpectedPacket
/-! Read back the entire original roll, so the kernel need not unfold a
deep finite function at any particular very large LP word. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 260000
set_option quotPrecheck false
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork ForestMeter
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
local notation "C" => (a.w.toCode p scr a.o List.mem_finRange)
local notation "P" => (a.expectedPage H scr p)
local notation "XX" => a.z.2.key.Points (X:=Fin a.n)
local notation "EE" => a.z.2.key.Cells
local notation "xs₀" => (P).img.points
local notation "es₀" => ((P).img.ordinals (P).keys).1.es
local notation "xxN" => @listing_size XX (C).xDec (C).xFin xs₀ (P).keys.points.2 (P).keys.points.1
local notation "eeN" => @listing_size EE (C).eDec (C).eFin (es₀).data (es₀).total (es₀).unique
attribute [local irreducible] Fintype.card rollCode Snapshot.ordinals
theorem originalRollMap (nx:(xs₀).length=@Fintype.card XX (C).xFin) (ne:(es₀).data.length=@Fintype.card EE (C).eFin):
    rollCode C xs₀ (es₀).data (P).keys.points.2 (es₀).total nx ne=a.expectedLottery p scr:=by
  unfold expectedLottery
  rfl
theorem originalRollLists:rollCode C xs₀ (es₀).data (P).keys.points.2 (es₀).total xxN eeN=a.expectedLottery p scr:=
  a.originalRollMap p scr xxN eeN
#print axioms originalRollMap
#print axioms originalRollLists
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
