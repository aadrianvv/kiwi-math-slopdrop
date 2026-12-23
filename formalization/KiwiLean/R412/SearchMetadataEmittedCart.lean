import KiwiLean.R412.SearchMetadataPageFields
import KiwiLean.R412.SearchMetadataClockBinding
/-! Bind the actual physical cell extracted by bareCode to its fully
verified clock cart. The named source/length equalities below are
only a readback device, never inputs to running the emitted page. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork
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
end PageMeta
namespace PriceCase
variable (H) (a:PriceCase h k) (scr:a.z.2.key.Script)
    (host:(∃p,placementBook H a.z.2.key=some p) ∧ Nonempty a.z.2.key.Cells)
    (width:ℕ) (eq:width=a.d) (p:Placement H a.z.2.key) (hp:placementBook H a.z.2.key=some p)
set_option quotPrecheck false
local notation "v" => (a.put H scr host width eq).1
local notation "S" => (a.currentImage p scr).1
theorem put_cart (M:ℕ): HEq ((v).cart M) (a.publishedCart p scr M) := by
  have B:=a.put_reads H scr host width eq p hp
  have P:(v).tile.place=p:=congrArg HostTile.place B.2.2.1
  have J:=Snapshot.cellCart_congr (v).img S P B.2.2.2.2 (v).keys (a.pageKeys p scr) a.o M
  exact J.trans (a.publishedCart_public p scr M).symm
theorem put_cart_topology [Nonempty a.z.2.key.Cells] (M:ℕ):
    let B:=a.put_reads H scr host width eq p hp
    let W:=a.put_numeric H scr host width eq p hp
    ((v).cartAs B.1 W.1 M).Topology (a.w.toCode p scr a.o List.mem_finRange).scales M := by
  intro B W
  have J:(v).cartAs B.1 W.1 M=a.publishedCart p scr M:=eq_of_heq
    (((v).cartAs_heq B.1 W.1 M).trans (a.put_cart H scr host width eq p hp M))
  rw [J];exact a.publishedCart_topology p scr M
#print axioms put_cart
#print axioms put_cart_topology
end PriceCase
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
