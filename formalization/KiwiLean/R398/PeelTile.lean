import KiwiLean.R398.PeelStrategy

/-!
# Intersecting hexagonal tiles have equal or adjacent centers

Rounding y then x gives a squared covering bound 7/16, enough to
exclude every difference outside the six nearest lattice neighbors.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Cardy Metric
open scoped Topology
noncomputable section

theorem tile_distance {z : ℂ} {s : Site} (h : z ∈ tile s) : dist z (center s) ≤ 2/3 := by
  let v : ℤ := round (z.im * 2 / Real.sqrt 3)
  let u : ℤ := round (z.re - (v:ℝ)/2)
  have sp : 0 < Real.sqrt 3 := by positivity
  have re : |z.re - ((u:ℝ) + v/2)| ≤ 1/2 := by
    rw [add_comm,← sub_sub]
    exact abs_sub_round _
  have im : |z.im - Real.sqrt 3 * (v:ℝ)/2| ≤ Real.sqrt 3/4 := by
    have le : |z.im * 2 / Real.sqrt 3 - v| ≤ 1/2 := abs_sub_round _
    rw [show z.im - Real.sqrt 3 * (v:ℝ)/2 =
      (z.im * 2 / Real.sqrt 3 - v) * (Real.sqrt 3/2) by field_simp,
      abs_mul,abs_of_pos (by positivity : 0 < Real.sqrt 3/2)]
    linarith [mul_le_mul_of_nonneg_right le (show 0 ≤ Real.sqrt 3/2 by positivity)]
  have re₂ := pow_le_pow_left₀ (abs_nonneg _) re 2
  have im₂ := pow_le_pow_left₀ (abs_nonneg _) im 2
  rw [sq_abs] at re₂ im₂
  apply (h (u,v)).trans
  rw [Complex.dist_eq_re_im,Real.sqrt_le_iff]
  refine ⟨by norm_num,?_⟩
  change (z.re-((u:ℝ)+v/2))^2 + (z.im-Real.sqrt 3 * (v:ℝ)/2)^2 ≤ (2/3:ℝ)^2
  linarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem center_diff (s t : Site) : dist (center s) (center t) = euclideanRadius (s-t) := by
  have eq : equilateral (s-t) = equilateral s - equilateral t := by
    rw [eq_sub_iff_add_eq,← equilateral_add,sub_add_cancel]
  rw [center_dist,dist_eq_norm,euclideanRadius,eq]

theorem close_site {s : Site} (h : euclideanRadius s ≤ 4/3) :
    |s.1| < 2 ∧ |s.2| < 2 ∧ |s.1+s.2| < 2 := by
  have q := pow_le_pow_left₀ (show 0 ≤ euclideanRadius s from norm_nonneg _) h 2
  rw [euclideanRadius_sq] at q
  have r : |(s.1:ℝ)| < 2 ∧ |(s.2:ℝ)| < 2 ∧ |(s.1:ℝ)+s.2| < 2 := by
    have a := sq_nonneg (s.1:ℝ)
    have b := sq_nonneg (s.2:ℝ)
    have c := sq_nonneg ((s.1:ℝ)+s.2)
    refine ⟨?_,?_,?_⟩ <;> rw [← sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2),sq_abs] <;>
      linarith
  exact_mod_cast r

theorem touching {s t : Site} {z : ℂ} (a : z ∈ tile s) (b : z ∈ tile t) :
    s = t ∨ adjacent s t := by
  have cmp : euclideanRadius (t-s) ≤ 4/3 := by
    rw [← center_diff]
    have d := dist_triangle (center t) z (center s)
    rw [dist_comm (center t) z] at d
    linarith [tile_distance a,tile_distance b]
  obtain ⟨x,y,w⟩ := close_site cmp
  simp only [Prod.fst_sub,Prod.snd_sub] at x y w
  rw [Prod.ext_iff,adjacent]
  rw [abs_lt] at x y w
  simp only [abs_eq (by norm_num : (0:ℤ) ≤ 1)]
  omega

theorem tile_closed (s : Site) : IsClosed (tile s) := by
  have eq : tile s = ⋂ q : Site, {z | dist z (center s) ≤ dist z (center q)} := by
    ext z
    simp [tile]
  rw [eq]
  exact isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)

theorem origin_tile : (0:ℂ) ∈ tile 0 := by
  intro q
  have h : center 0 = 0 := norm_eq_zero.mp ((center_norm 0).trans euclideanRadius_zero)
  rw [h,dist_self]
  exact dist_nonneg

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
