import KiwiLean.R404.RingRimWalkGrid
import KiwiLean.R398.PeelCorners
/-! # Exact lattice corner replaces the selected good harmonic angle on the same closed hexagon
Both its coordinate on the remote chart and its physical position are controlled.
No pointwise prime-end convergence assumption about every corner appears. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set Metric Complex Real Boundary KiwiLean.R404.Triangular
theorem replica_corner_after_localization {W:Set Site} (J:DiskMap W) (dom:Domain W)
    {c b a e:ℝ} (cp:0<c) {y:ℂ}
    (good:∃θ∈Icc a (a+b),dist ((c:ℂ)⁻¹*J.map (direction θ)) y<e) :
    ∃X:ℂ,Corner X ∧ X∈frontier (tileRegion W) ∧
      dist (J.project X) (direction a)≤tileConstant*(radius W)^(-holder)+b ∧
      dist ((c:ℂ)⁻¹*X) y<2/c+e :=by
  obtain ⟨θ,loc,fit⟩:=good
  let P:Pointed W:=⟨J,1,norm_one⟩
  have ep (s:ℝ):P.edge s=J.map (direction s):=by simp only [P,Pointed.edge,one_mul]
  obtain ⟨s,_,corner,x,xv,hx,hθ⟩:=P.corner_near dom θ
  have pix:=J.power_mesh x xv _ hx _ hθ
  have rangeJ:J.project (P.edge θ)=direction θ:=by rw [ep,J.left (mem_closedBall_zero_iff.mpr (Boundary.unit θ).le)]
  rw [rangeJ] at pix
  have angle:dist (direction θ) (direction a)≤b:=
    (Boundary.upper θ a).trans (by rw [abs_of_nonneg (sub_nonneg.mpr loc.1)];linarith only [loc.2])
  have cell:dist (P.edge s) (P.edge θ)≤2:=by
    have d:=dist_triangle (P.edge s) (center x) (P.edge θ)
    rw [dist_comm (center x)] at d
    linarith only [d,tile_bound hx,tile_bound hθ]
  have scale:dist ((c:ℂ)⁻¹*P.edge s) ((c:ℂ)⁻¹*P.edge θ)≤2/c:=by
    rw [dist_eq_norm,←mul_sub,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos cp,
      ←dist_eq_norm,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left cell (inv_nonneg.mpr cp.le)
  refine ⟨P.edge s,corner,P.edge_mem _,(dist_triangle ..).trans (add_le_add pix angle),?_⟩
  rw [←ep] at fit
  exact (dist_triangle ..).trans_lt (add_lt_add_of_le_of_lt scale fit)
#print axioms replica_corner_after_localization
end KiwiLean.R398.Arm.Transform.Stop.Peel
