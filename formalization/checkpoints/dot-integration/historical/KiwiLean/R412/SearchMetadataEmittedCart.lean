import KiwiLean.R412.SearchMetadataPageFields
import KiwiLean.R412.SearchMetadataPutOriginal
import KiwiLean.R412.SearchMetadataClockBinding
/-! Bind the actual physical cell extracted by bareCode to its fully
verified clock cart. The named source/length equalities below are
only a readback device, never inputs to running the emitted page. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork ForestMeter
variable {h n k:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
namespace Snapshot
variable {b:Shape h} {p q:Placement H b} {scr:b.Script} {I C:Type}
theorem cellCart_congr (s:Snapshot b I C p scr n) (t:Snapshot b I C q scr n) (v:p=q)
    (J:HEq s t) (K:s.Keys) (L:t.Keys) (o:Fin n) (M:ℕ) : HEq (s.cellCart K o M) (t.cellCart L o M) := by
  subst q;obtain rfl:=eq_of_heq J;rfl
end Snapshot
namespace PageMeta
variable {z:SerialCell h (Fin n)} {scr:z.2.key.Script} (v:PageMeta H z scr)
def cart (M:ℕ):=v.img.cellCart v.keys v.origin M
def cartAs {I:Type} {m:ℕ} (L:v.I=I) (W:v.img.col.length=m) (M:ℕ):ClockCart (z.2.key.Points (X:=Fin n)) I m :=
  cast (congrArg₂ (ClockCart (z.2.key.Points (X:=Fin n))) L W) (v.cart M)
theorem cartAs_heq {I:Type} {m:ℕ} (L:v.I=I) (W:v.img.col.length=m) (M:ℕ):
    HEq (v.cartAs L W M) (v.cart M) := by subst I;subst m;rfl
theorem cartAs_eq {I:Type} {m:ℕ} (L:v.I=I) (W:v.img.col.length=m) (M:ℕ)
    (c:ClockCart (z.2.key.Points (X:=Fin n)) I m) (t:HEq (v.cart M) c):v.cartAs L W M=c:=
  eq_of_heq ((v.cartAs_heq L W M).trans t)
end PageMeta
namespace PriceCase
variable (H) (a:PriceCase h k) (scr:a.z.2.key.Script)
    (host:(∃p,placementBook H a.z.2.key=some p) ∧ Nonempty a.z.2.key.Cells)
    (width:ℕ) (eq:width=a.d) (p:Placement H a.z.2.key) (hp:placementBook H a.z.2.key=some p)
set_option quotPrecheck false
local notation "v" => (a.put H scr host width eq).1
local notation "S" => (a.currentImage p scr).1
include hp in
theorem put_cart (M:ℕ): HEq ((v).cart M) (a.publishedCart p scr M) := by
  let _ : Nonempty a.z.2.key.Cells:=host.2
  have B:=a.put_original_page p scr host width eq hp
  let Q (u:PageMeta H a.z scr):Prop:=HEq (u.cart M) (a.publishedCart p scr M)
  exact (congrArg Q B).mpr (a.publishedCart_public p scr M).symm
local notation "TT" => a.w.rawTables a.z.2.key.standardWords (Route.candidates a.z.2.key.RawRays) a.o (a.w.listing a.z.2.key.standardPrint List.mem_finRange).column.toEmbedding
attribute [local irreducible] Shape.rowSteps Shape.ruledAt Shape.siteAt
theorem put_cart_topology [Nonempty a.z.2.key.Cells] (M:ℕ):
    let B:=a.put_reads H scr host width eq p hp
    let W:=a.put_numeric H scr host width eq p hp
    ((v).cartAs (I:=a.w.Label) (m:=a.w.numCols) B.1 W.1 M).Topology TT M := by
  intro B W
  have J:=(v).cartAs_eq B.1 W.1 M (a.publishedCart p scr M) (a.put_cart H scr host width eq p hp M)
  let Q (c:ClockCart (a.z.2.key.Points (X:=Fin a.n)) a.w.Label a.w.numCols):Prop:=c.Topology TT M
  exact (congrArg Q J).mpr (a.publishedCart_topology p scr M)
#print axioms put_cart
#print axioms put_cart_topology
end PriceCase
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
