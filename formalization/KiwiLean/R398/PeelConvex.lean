import KiwiLean.R398.PeelGauge

/-!
# Quantitative star shape in an individual tile

Along the segment from the center to any point of a closed tile
one can fit balls whose radii decrease linearly to zero. This uses
only the lattice separation and convexity of the Voronoi cell.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real
open scoped Topology
noncomputable section

theorem affine_distances (x y v w : ℂ) (a b : ℝ) (ab : a+b=1) :
    dist (a • v + b • w) x ^ 2 - dist (a • v + b • w) y ^ 2 =
      a * (dist v x ^ 2 - dist v y ^ 2) + b * (dist w x ^ 2 - dist w y ^ 2) := by
  rw [show b = 1-a by linarith only [ab]]
  simp only [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

theorem tile_convex (s : Site) : Convex ℝ (tile s) := by
  intro v hv w hw a b ha hb ab t
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg,← sub_nonpos,affine_distances _ _ _ _ _ _ ab]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha
    (sub_nonpos.mpr (pow_le_pow_left₀ dist_nonneg (hv t) 2)))
    (mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr (pow_le_pow_left₀ dist_nonneg (hw t) 2)))

theorem tile_inner (s : Site) : ball (center s) (1/2) ⊆ tile s := by
  intro z hz t
  rcases eq_or_ne s t with rfl|ne
  · exact le_rfl
  · have tr := dist_triangle (center s) z (center t)
    rw [dist_comm (center s) z] at tr
    linarith only [tr,separated ne,mem_ball.mp hz]

def spoke (s : Site) (z : ℂ) (t : ℝ) := center s + (t:ℂ)*(z-center s)

theorem spoke_zero (s : Site) (z : ℂ) : spoke s z 0 = center s := by simp [spoke]

theorem spoke_one (s : Site) (z : ℂ) : spoke s z 1 = z := by simp [spoke]

theorem spoke_diff (s : Site) (z : ℂ) (t : ℝ) :
    HasDerivAt (spoke s z) (z-center s) t := by
  exact (((hasDerivAt_id' t).ofReal_comp.mul_const (z-center s)).const_add (center s)).congr_deriv
    (by rw [Complex.ofReal_one,one_mul])

theorem spoke_ball {s : Site} {z : ℂ} (hit : z ∈ tile s) {t : ℝ} (ht : t ∈ Ico 0 1) :
    ball (spoke s z t) ((1-t)/2) ⊆ tile s := by
  intro w hw
  have pos := sub_pos.mpr ht.2
  let v := center s + (w-spoke s z t)/((1-t:ℝ):ℂ)
  have mv : v ∈ tile s := by
    apply tile_inner
    rw [mem_ball,dist_eq_norm] at hw ⊢
    rw [show v-center s = (w-spoke s z t)/((1-t:ℝ):ℂ) by unfold v;ring,
      norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,div_lt_iff₀ pos]
    linarith only [hw]
  have eq : (1-t) • v + t • z = w := by
    have ne := Complex.ofReal_ne_zero.mpr pos.ne'
    rw [Complex.real_smul,Complex.real_smul]
    unfold v
    rw [mul_add,mul_div_cancel₀ _ ne]
    unfold spoke
    push_cast
    ring
  exact eq ▸ tile_convex s mv hit pos.le ht.1 (by ring)

theorem spoke_inside {V : Set Site} {s : Site} {z : ℂ} (hs : s ∈ V) (hit : z ∈ tile s)
    {t : ℝ} (ht : t ∈ Ico 0 1) : ball (spoke s z t) ((1-t)/2) ⊆ tileRegion V :=
  interior_maximal (fun _ hw => mem_union.mpr ⟨s,hs,spoke_ball hit ht hw⟩) isOpen_ball

theorem spoke_closed {V : Set Site} {s : Site} {z : ℂ} (hs : s ∈ V) (hit : z ∈ tile s) :
    MapsTo (spoke s z) (Icc 0 1) (closure (tileRegion V)) := by
  have inner : MapsTo (spoke s z) (Ico 0 1) (tileRegion V) := fun _ ht =>
    spoke_inside hs hit ht (mem_ball_self (half_pos (sub_pos.mpr ht.2)))
  rw [← closure_Ico (by norm_num : (0:ℝ) ≠ 1)]
  exact inner.closure (by unfold spoke;fun_prop)

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
