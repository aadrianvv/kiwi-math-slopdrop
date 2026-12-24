import KiwiLean.R398.CardyGridPath

/-!
# The mesoscopic error at lattice vertices

After subtracting an affine reference of slope F(u), each axial
increment is precisely a unit-vector multiple of the midpoint
difference controlled by the interior estimate.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC.Grid

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section


variable {V : Set Site} {D : Pointed V} {ξ K : ℝ} {w u : ℂ}
  {F : ℂ → ℂ} {P : Site → ℂ} {a x y : Site}

def residual (P : Site → ℂ) (c : ℂ) (x : Site) := P x-center x*c

theorem Integrates.axial_inc (p : Integrates V F P) (e : axial x y)
    (hx : x ∈ V) (hy : y ∈ V) : Inc F P x y := by
  rcases e with rfl|rfl|rfl|rfl
  · exact p.east hx hy
  · exact p.north hx hy
  · exact (p.east hy hx).symm
  · exact (p.north hy hx).symm

theorem axial_error (e : axial x y) (i : Inc F P x y) (c : ℂ) :
    ‖residual P c x-residual P c y‖ = ‖F (middle x y)-c‖ := by
  have eq : residual P c x-residual P c y = (center x-center y)*(F (middle x y)-c) := by
    unfold residual
    unfold Inc at i
    linear_combination -i
  rw [eq,norm_mul,← dist_eq_norm,unit_distance e.adj,one_mul]

theorem Integrates.local_step (p : Integrates V F P) (q : Budget ξ (radius V))
    (ctrl : InteriorControl V F ξ K) (hz : w ∈ zone D ξ) (hu : InteriorMid V u)
    (near : dist u w ≤ 2) (nx : dist (center x) w ≤ 9*sample ξ (radius V))
    (ny : dist (center y) w ≤ 9*sample ξ (radius V)) (e : axial x y) :
    ‖residual P (F u) x-residual P (F u) y‖ ≤
      K*(10*sample ξ (radius V)/physical ξ (radius V))^ξ := by
  have hx : x ∈ V := close_inside q hz (by linarith only [nx,q.sample_large,q.sample_small])
  have hy : y ∈ V := close_inside q hz (by linarith only [ny,q.sample_large,q.sample_small])
  have cmp := dist_triangle (middle x y) (center x) w
  rw [middle_half e.adj] at cmp
  rw [axial_error e (p.axial_inc e hx hy)]
  exact ctrl _ _ (by linarith only [q.sample_large]) (by linarith only [q.sample_small])
    w (zone_room q hz) _ u ⟨_,hx,_,hy,e.adj,rfl⟩ hu
    (by linarith only [nx,cmp,q.sample_large]) (by linarith only [near,q.sample_large])

def allowance (ξ K m : ℝ) := 8*sample ξ m * (K*(10*sample ξ m/physical ξ m)^ξ)

theorem Integrates.vertex_error (p : Integrates V F P) (q : Budget ξ (radius V))
    (ctrl : InteriorControl V F ξ K) (kp : 0 ≤ K) (hz : w ∈ zone D ξ) (hu : InteriorMid V u)
    (near : dist u w ≤ 2) (anchor : dist w (center a) ≤ 1)
    (nx : dist (center x) w ≤ sample ξ (radius V)+2) :
    ‖residual P (F u) x-residual P (F u) a‖ ≤ allowance ξ K (radius V) := by
  have len : (taxi x a:ℝ) ≤ 8*sample ξ (radius V) := by
    linarith only [taxi_le x a,dist_triangle (center x) w (center a),nx,anchor,q.sample_large]
  have b := telescope q.sample_large anchor (fun i j => p.local_step q ctrl hz hu near
    (x := i) (y := j)) len
  have sp := (show (0:ℝ) < 100 by norm_num).trans_le q.sample_large
  have dp := q.depth_pos
  exact b.2.trans (mul_le_mul_of_nonneg_right len (by positivity))

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC.Grid
