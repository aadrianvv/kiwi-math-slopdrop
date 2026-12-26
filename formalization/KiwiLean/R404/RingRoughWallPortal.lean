import KiwiLean.R404.RingRoughWallRemote

/-! Every clipped radial probe has macroscopic separation. The lower
bound holds for the entire terminal rectangle on every sufficiently
fine mesh, including the thin inside edge of a pixel union. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {p q : Tile}

theorem cropped {A B : Banks} (h : p ∈ clip A B) (n : ℕ) {x : Site} (hx : x ∈ (p n).sites) :
    x ∈ sites A n ∧ x ∈ sites B n := by
  have here : x ∈ sites (clip A B) n := ⟨p,h,hx⟩
  rwa [sites_clip] at here

theorem row_gap {l r : ℕ} (size : 4 ≤ l) {x y : Site} (rad : latticeDist 0 x = l*r)
    {j : Fin (8*(2*l))} (hit : y ∈ gate r (rowPoint (2*l) r j)) :
    l*r ≤ 2*latticeDist x y := by
  have far := (latticeDist_triangle 0 y _).trans (Nat.add_le_add
    (latticeDist_triangle 0 x y) (show latticeDist y (rowPoint (2*l) r j) ≤ 2*r by
      rw [latticeDist_comm];exact hit))
  rw [row_dist (row_mem.mpr ⟨j,rfl⟩),rad,mul_assoc] at far
  have := Nat.mul_le_mul_right r size
  omega

theorem portal_remote {z : ℕ → Site} {M : PortalCutoff} {H : Probe}
    (mem : H ∈ portals z M) (hp : p ∈ H.crop.P) (hq : q ∈ H.crop.Q) : Remote p q := by
  simp only [portals,mem_iUnion,mem_range] at mem
  obtain ⟨v,u,a,vu,ap,wide,C,cp,m,_,⟨b,i,j⟩,rfl⟩ := mem
  let l := C*m
  have mp : 0 < m := Nat.pos_of_ne_zero (by intro eq; have := i.isLt; simp [eq] at this)
  have size : 4 ≤ l := cp.trans (Nat.le_mul_of_pos_right _ mp)
  have lp : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  refine ⟨a/4,by positivity,?_⟩
  filter_upwards [mesh_big.eventually (Rim.flat_disk vu).choose_spec.2,
    (mesh_big.const_mul_atTop ap).eventually (eventually_ge_atTop (2*(l:ℝ)+2))]
    with n dom large x hx y hy
  let N := meshRadius n
  let r := Rim.roadWidth a C m N
  have np := mesh_pos n
  change 2*(l:ℝ)+2 ≤ (a:ℝ)*N at large
  have hi : (a:ℝ)*N < ((r:ℝ)+1)*l := (div_lt_iff₀ lp).mp (Nat.lt_floor_add_one _)
  have low : (r:ℝ)*l ≤ (a:ℝ)*N := (le_div_iff₀ lp).mp (Nat.floor_le
    (div_nonneg (mul_nonneg ap.le np.le) lp.le))
  have rad : latticeDist 0 x = l*r := by
    have mem : x ∈ sites (sectionAt (fun n => Rim.roadWidth a C m (meshRadius n)) i) n :=
      (cropped hp n hx).1
    rw [sites_section] at mem
    exact mem.1
  change (a:ℝ)/4*N ≤ (latticeDist x y:ℝ)
  cases j with
  | none =>
    have edge : y ∈ sites (Banks.edge (pixels (Rim.portalGrid v u vu))) n := (cropped hq n hy).1
    rw [sites_edge,sites_pixels] at edge
    obtain ⟨t,adj,out⟩ := edge.2
    have high : v*N ≤ euclideanRadius t := le_of_not_gt fun h => out (dom.1 h)
    have bound := (latticeDist_triangle 0 y t).trans
      (Nat.add_le_add (latticeDist_triangle 0 x y) (adjacent_latticeDist_le_one adj))
    rw [rad] at bound
    have cost : (latticeDist 0 t:ℝ) ≤ (l:ℝ)*r+latticeDist x y+1 := by exact_mod_cast bound
    linarith only [high,euclideanRadius_le_two_latticeDist_zero t,cost,low,large,
      mul_lt_mul_of_pos_right wide np,lp]
  | some t =>
    have edge : y ∈ sites (row (fun n => Rim.roadWidth a C m (meshRadius n)) t) n :=
      (cropped hq n hy).1
    rw [sites_row] at edge
    have cost : (l:ℝ)*r ≤ 2*(latticeDist x y:ℝ) := by exact_mod_cast row_gap size rad edge
    linarith only [cost,hi,large]

#print axioms portal_remote
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
