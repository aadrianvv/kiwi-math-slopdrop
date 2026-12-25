import KiwiLean.R404.RingBankEndpointTrim
/-! # All same-color tiles touching an interior arc are exposed bank tiles
A boundary hexagon at a three-way corner cannot escape this estimate:
choose an exterior hexagon containing that same corner, giving an actual exposed neighbor. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Metric MeasureTheory Real Cardy Boundary KiwiLean.R404.Triangular
theorem tile_bank_inside {V : Set Site} (D : Pointed V) {a b r : ℝ} (mesh : D.Mesh r)
    (rp : 0<r) (ap : 0≤a) (bt : b≤2*π) {x : Site} (vx : x∈V) {t : ℝ}
    (cut : t∈Ioo (a+8*r) (b-8*r)) (hx : D.edge t∈tile x) : x∈D.openArcBank a b := by
  have border := D.edge_mem t
  rw [frontier_tiles] at border
  obtain ⟨y,hy,hit⟩ := mem_union.mp border.2
  have ex : Exposed V x y := ⟨vx,hy,(touching hx hit).resolve_left (fun eq => hy (eq ▸ vx))⟩
  let z := D.offset (middle x y)
  have pin : D.edge z = middle x y := D.edge_offset ex.mem
  have cap := mesh x vx (D.edge z) (pin.symm ▸ middle_tile ex.adj) _ hx
  rw [D.edge_dist] at cap
  exact ⟨y,ex,KiwiLean.R404.RingTransfer.bank_interior rp ap bt cut.1 cut.2
    (D.offset_pos _) (D.offset_le _) (fun br => no_wrap (u:=8*r) (by positivity) br (by linarith only [cap]))⟩
theorem lost_contact {V : Set Site} (D : Pointed V) {a b r t:ℝ} (mesh:D.Mesh r) (rp:0<r)
    (ap:0≤a) (bt:b≤2*π) {x:Site} (vx:x∈V) (inArc:t∈Icc a b)
    (hx:D.edge t∈tile x) (no:x∉D.openArcBank a b) :
    D.tipDist a x≤9*r ∨ D.tipDist b x≤9*r := by
  have small : ¬t∈Ioo (a+8*r) (b-8*r) := fun h => no (D.tile_bank_inside mesh rp ap bt vx h hx)
  have near : dist (D.relative (center x)) (direction t) ≤ r := by
    rw [← D.relative_edge t,D.relative_dist]
    exact mesh x vx _ (center_tile _) _ hx
  have lift (z:ℝ) (d : |t-z|≤8*r) : D.tipDist z x≤9*r :=
    (dist_triangle _ (direction t) _).trans (by linarith only [near,(Boundary.upper t z).trans d])
  by_cases left : a+8*r<t
  · have right : b-8*r≤t := le_of_not_gt (fun h => small ⟨left,h⟩)
    exact .inr (lift _ (by rw [abs_of_nonpos (sub_nonpos.mpr inArc.2)]; linarith only [right]))
  exact .inl (lift _ (by rw [abs_of_nonneg (sub_nonneg.mpr inArc.1)]; linarith only [le_of_not_gt left]))
#print axioms lost_contact
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
