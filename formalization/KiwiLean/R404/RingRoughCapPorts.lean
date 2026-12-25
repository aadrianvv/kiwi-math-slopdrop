import KiwiLean.R404.RingRoughSiteGauge
import KiwiLean.R404.RingClosedBankTiles
/-! # The four genuine port inequalities in the normalized chart at angle π
Flanking arcs stay a distance comparable to their aperture H. The central
arc stays inside the affine gate, whereas the opposite arc stays outside it. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Metric Real Cardy Boundary KiwiLean.R404.Triangular
private theorem flank_dist {H u:ℝ} (hin:H≤|u-π|) (lo:0≤u) (hi:u≤2*π):
    H/2≤dist (direction u) (direction π):=by
  have cap:|u-π|≤π:=abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  have pp:=Boundary.lower cap
  linarith only [hin,pp]
theorem left_flank_price {V:Set Site} (D:Pointed V) {ε H:ℝ} (mesh:D.Mesh ε) (hp:0≤H)
    {x:Site} (hx:x∈D.arcTiles (1/2) (π-H)):H/2-ε≤D.tipDist π x:=by
  apply D.arc_any_far mesh _ hx
  intro t ht
  have lo:0≤t:=le_trans (by norm_num) ht.1
  have hh:t≤π:=by linarith only [ht.2,hp]
  refine flank_dist ?_ lo (by linarith only [hh,pi_pos])
  rw [abs_of_nonpos (sub_nonpos.mpr hh)]
  linarith only [ht.2]
theorem right_flank_price {V:Set Site} (D:Pointed V) {ε H:ℝ} (mesh:D.Mesh ε) (hp:0≤H)
    {x:Site} (hx:x∈D.arcTiles (π+H) (2*π-1/2)):H/2-ε≤D.tipDist π x:=by
  apply D.arc_any_far mesh _ hx
  intro t ht
  have hh:π≤t:=by linarith only [ht.1,hp]
  refine flank_dist ?_ (pi_pos.le.trans hh) (by linarith only [ht.2])
  rw [abs_of_nonneg (sub_nonneg.mpr hh)]
  linarith only [ht.1]
theorem central_guard_price {V:Set Site} (D:Pointed V) {ε H:ℝ} (mesh:D.Mesh ε)
    {x:Site} (hx:x∈D.arcTiles (π-H) (π+H)):D.guardLevel x≤H+ε:=by
  obtain ⟨vx,t,interval,hit⟩:=hx
  have ct:|t-π|≤H:=abs_le.mpr ⟨by linarith only [interval.1],by linarith only [interval.2]⟩
  have localise:dist (D.relative (center x)) (direction t)≤ε:=by
    rw [←D.relative_edge t,D.relative_dist];exact mesh x vx _ (center_tile _) _ hit
  apply (D.guardLevel_le_tip x).trans
  change dist (D.relative (center x)) (direction π)≤_
  exact (dist_triangle _ (direction t) _).trans ((add_le_add localise ((Boundary.upper t π).trans ct)).trans_eq (add_comm _ _))
theorem remote_guard_price {V:Set Site} (D:Pointed V) {ε:ℝ} (mesh:D.Mesh ε)
    {x:Site} (hx:x∈D.arcTiles (2*π-1/2) (2*π+1/2)):3/2-ε≤D.guardLevel x:=by
  obtain ⟨vx,t,interval,hit⟩:=hx
  have ct:|t-2*π|≤1/2:=abs_le.mpr ⟨by linarith only [interval.1],by linarith only [interval.2]⟩
  have old:=D.guard_value_at_remote ct
  have cost:=D.guardLevel_touch mesh vx hit
  linarith only [old,cost]
#print axioms left_flank_price
#print axioms right_flank_price
#print axioms central_guard_price
#print axioms remote_guard_price
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
