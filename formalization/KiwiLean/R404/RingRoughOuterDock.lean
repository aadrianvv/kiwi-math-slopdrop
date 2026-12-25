import KiwiLean.R404.RingRoughSiteGauge
import KiwiLean.R404.RingRoughCapConnector
import KiwiLean.R404.RingSpanningGeometry
/-! # A connected far port on the far side of the affine supporting line
Every raw arm stopping at chord b reaches the same far component. No global
Euclidean exterior path or disconnecting chart-circle assertion is required. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Complex Metric Real Cardy Boundary KiwiLean.R404.Triangular KiwiLean.R404.RingTransfer
def guardInterior {V:Set Site} (D:Pointed V) (r:ℝ):Set Site:={v|D.guardLevel v<r}
def remoteDock {V:Set Site} (D:Pointed V) (r:ℝ) (q:Site):Set Site:=rimPiece (V\D.guardInterior r) q
theorem remoteDock_contains {V:Set Site} (D:Pointed V) {r b t:ℝ} (bp:0≤b)
    (far:b^2/2≤3/2) (tiny:r≤b^2/2-tileConstant*(radius V)^(-holder))
    (nearAxis:|t-2*π|≤1/2) {s:Site} (vs:s∈V) (mark:D.edge t∈tile s)
    {x:Site} (vx:x∈V) (out:b≤D.tipDist π x):x∈D.remoteDock r s:=by
  let f:=faceLevel D.d⁻¹
  have lips:=faceLevel_lip (u:=D.d⁻¹) (by rw [norm_inv,D.unit,inv_one])
  have b2:b^2≤(D.tipDist π x)^2:=pow_le_pow_left₀ bp out 2
  have good:b^2/2≤f (D.project (center x)):=by
    change b^2/2≤D.guardLevel x
    linarith only [b2,D.chord_sq_le_guardLevel vx]
  have p:=chart_superlevel_to_bank D.toDiskMap f lips (faceLevel_convex _) vx vs
    (D.closed t) mark (far.trans (D.guard_value_at_remote nearAxis)) good
  apply p.symm.mono
  intro v m
  exact ⟨m.1,(tiny.trans m.2).not_gt⟩
theorem remoteDock_to_mark {V:Set Site} (D:Pointed V) {r:ℝ} {s x:Site}
    (mem:x∈D.remoteDock r s):Walk (V\D.guardInterior r) x s:=mem.symm
#print axioms remoteDock_contains
#print axioms remoteDock_to_mark
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
