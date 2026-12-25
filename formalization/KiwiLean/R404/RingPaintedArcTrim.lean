import KiwiLean.R404.RingClosedBankTiles
import KiwiLean.R404.RingPaintedEndpointCharge
import KiwiLean.R404.RingShoreAway
import Mathlib.Data.Fin.VecNotation
/-! # Exact two-bank transfer for *any* coloring of the central round patch

Only the original Bernoulli colors price the exceptional event; the new
colors can be chosen after all original spins have been seen. The two
opposite angular intervals can be either complementary pair. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set MeasureTheory Metric Real Cardy Boundary KiwiLean.R404.Triangular
open KiwiLean.R404.Triangular.PivotalAngle KiwiLean.R404.Triangular.RimRead
def ends4 (a b c d : ℝ) : Fin 4 → ℝ := ![a,b,c,d]
theorem round_off_arc {V : Set Site} (D : Pointed V) {s l h : ℝ}
    (small:10*s<1) (room:10*s+tileConstant*(radius V)^(-holder)<1) {x : Site}
    (hx:x∈D.arcTiles l h) : x∉roundTiles D.toDiskMap s := by
  obtain ⟨_,t,_,hit⟩ := hx
  intro cx
  have within : D.edge t ∈ unionTiles (roundTiles D.toDiskMap s) := mem_union.mpr ⟨x,cx,hit⟩
  have near := mem_closedBall_zero_iff.mp ((roundTiles_chart D.toDiskMap small).2 ⟨_,within,rfl⟩)
  have bd := D.edge_mem t
  have ins := D.toDiskMap.inside (frontier_subset_closure bd) (near.trans_lt room)
  rw [(show IsOpen (tileRegion V) from isOpen_interior).frontier_eq] at bd
  exact bd.2 ins
theorem painted_arc_trim {V : Set Site} (D : Pointed V) {g x X y Y e cut out s : ℝ}
    (gp:0<g) (xp:0≤x) (xx:x≤X) (yy:y≤Y) (yt:Y≤2*π)
    (mid:g≤y-X) (ends:g≤2*π+x-Y) (mesh:D.Mesh e) (ep:0<e) (fine:9*e≤cut)
    (low:out+e≤g/8) (small:10*s<1) (room:10*s+tileConstant*(radius V)^(-holder)<1)
    (deep:out≤1-(10*s+2*(tileConstant*(radius V)^(-holder))))
    {W : Set Site} {ω : Config} (unchanged:W∩(roundTiles D.toDiskMap s)ᶜ⊆openSites ω)
    (good:ω∉⋃i:Fin 4,arm V (D.tipDist (ends4 x X y Y i)) cut out) :
    across (W∩V) (D.arcTiles x X) (D.arcTiles y Y) ↔ across (W∩V) (D.openArcBank x X) (D.openArcBank y Y) := by
  let θ := ends4 x X y Y
  have sep (u v : ℝ) (hu:u∈Icc x X) (hv:v∈Icc y Y) :
      out+e≤dist (direction u) (direction v) := low.trans (separated_lifts gp mid ends hu hv)
  have l := D.arc_to_bank_charge θ 0 1 mesh ep fine xp (by change X≤2*π; linarith only [mid,gp,yy,yt])
    (v₀:=y) (v₁:=Y) (out:=out) (fun v hv => by
      rw [dist_comm (direction v) (direction (θ 0)),dist_comm (direction v) (direction (θ 1))]
      exact ⟨sep _ _ ⟨le_rfl,xx⟩ hv,sep _ _ ⟨xx,le_rfl⟩ hv⟩)
  have r := D.arc_to_bank_charge θ 2 3 mesh ep fine
    (by change 0≤y; linarith only [xp,xx,mid,gp]) yt (v₀:=x) (v₁:=X) (out:=out)
    (fun u hu => ⟨sep _ _ hu ⟨le_rfl,yy⟩,sep _ _ hu ⟨yy,le_rfl⟩⟩)
  apply painted_trim_iff (rho:=fun i=>D.tipDist (θ i)) (D.bank_arc_subset x X)
    (D.bank_arc_subset y Y) (fun u hu mu v hv _ => l u hu mu v hv)
    (fun v hv mv u hu _ => r v hv mv u hu) _ _ unchanged good
  · exact disjoint_left.mpr fun _ cx hit => hit.elim
      (fun hx => D.round_off_arc small room hx cx) (fun hx => D.round_off_arc small room hx cx)
  exact fun i u su uv => deep.trans (D.round_shore_clear small uv su (θ i))
#print axioms painted_arc_trim
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
