import KiwiLean.R398.PolygonDomain
import KiwiLean.R398.WiredWeight
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! Any complementary lattice walk traces a continuous path in the
complement of the actual Voronoi domain. The edge midpoint case follows
by closure of the open half-unit balls, not by assuming absence of
boundary contacts with inside tiles. -/

namespace KiwiLean.R398.Arm

open Set Metric Real
open KiwiLean.R404.Triangular
noncomputable section

theorem norm_site_ne_zero_ge_one {z : Site} (hz : z ≠ 0) : 1 ≤ euclideanRadius z := by
  let a := (z.1:ℝ)
  let b := (z.2:ℝ)
  have hn : a ≠ 0 ∨ b ≠ 0 := by
    by_cases ha : a = 0
    · right
      intro hb
      have ha' : z.1 = (0:ℤ) := by dsimp [a] at ha; exact_mod_cast ha
      have hb' : z.2 = (0:ℤ) := by dsimp [b] at hb; exact_mod_cast hb
      exact hz (Prod.ext ha' hb')
    · exact Or.inl ha
  have hpos : 0 < a^2+b^2 := by
    rcases hn with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)
  have hq : 0 < a^2+a*b+b^2 := by nlinarith [sq_nonneg (a+b)]
  have hi : 0 < z.1^2+z.1*z.2+z.2^2 := by dsimp [a,b] at hq; exact_mod_cast hq
  have hj : 1 ≤ z.1^2+z.1*z.2+z.2^2 := by omega
  have hreal : (1:ℝ) ≤ a^2+a*b+b^2 := by dsimp [a,b]; exact_mod_cast hj
  rw [← euclideanRadius_sq z] at hreal
  exact (sq_le_sq₀ zero_le_one (show 0 ≤ euclideanRadius z from norm_nonneg _)).mp (by rw [one_pow]; exact hreal)

theorem center_dist_ge_one {x y : Site} (h : x ≠ y) : 1 ≤ dist (center x) (center y) := by
  have he : equilateral (x-y) = equilateral x-equilateral y := by
    rw [sub_eq_add_neg,equilateral_add,KiwiLean.R398.equilateral_neg,sub_eq_add_neg]
  rw [center_dist,dist_eq_norm,← he]
  exact norm_site_ne_zero_ge_one (sub_ne_zero.mpr h)

theorem adjacent_center_dist {x y : Site} (h : adjacent x y) : dist (center x) (center y) = 1 := by
  rw [center_dist,dist_eq_norm]
  obtain ⟨d,h | h⟩ := adjacent_has_unit_orientation h
  · rw [h,equilateral_add,← neg_sub,add_sub_cancel_left,norm_neg]
    exact euclideanRadius_unit d
  · rw [h,equilateral_add,add_sub_cancel_left]
    exact euclideanRadius_unit d

theorem exterior_ball_half {U : Set Site} {x : Site} (hx : x ∉ U) :
    ball (center x) (1/2) ⊆ (tileRegion U)ᶜ := by
  intro z hz h
  have hh := interior_subset h
  obtain ⟨y,hh⟩ := mem_iUnion.mp hh
  obtain ⟨hy,hzy⟩ := mem_iUnion.mp hh
  have hb := center_dist_ge_one (show x ≠ y from fun e => hx (e ▸ hy))
  have hdist : dist z (center y) ≤ dist z (center x) := hzy x
  have ht := dist_triangle (center x) z (center y)
  rw [dist_comm (center x) z] at ht
  linarith [mem_ball.mp hz]

theorem exterior_closedBall_half {U : Set Site} {x : Site} (hx : x ∉ U) :
    closedBall (center x) (1/2) ⊆ (tileRegion U)ᶜ := by
  have hh := closure_minimal (exterior_ball_half hx) isOpen_interior.isClosed_compl
  rw [closure_ball (center x) (by norm_num)] at hh
  exact hh

private theorem adjacent_exterior_segment {U : Set Site} {x y : Site}
    (hx : x ∉ U) (hy : y ∉ U) (he : adjacent x y) :
    range (Path.segment (center x) (center y)) ⊆ (tileRegion U)ᶜ := by
  rintro z ⟨t,rfl⟩
  have hd := adjacent_center_dist he
  rcases le_or_gt (t:ℝ) (1/2) with h | h
  · apply exterior_closedBall_half hx
    rw [mem_closedBall]
    change dist (AffineMap.lineMap (center x) (center y) (t:ℝ)) (center x) ≤ 1/2
    rw [dist_lineMap_left,Real.norm_eq_abs,abs_of_nonneg t.property.1,hd,mul_one]
    exact h
  · apply exterior_closedBall_half hy
    rw [mem_closedBall]
    change dist (AffineMap.lineMap (center x) (center y) (t:ℝ)) (center y) ≤ 1/2
    rw [dist_lineMap_right,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr t.property.2),hd,mul_one]
    linarith

theorem complementaryWalk_path {U : Set Site} {x y : Site} (h : Walk Uᶜ x y) :
    ∃ p : Path (center x) (center y), range p ⊆ (tileRegion U)ᶜ := by
  obtain ⟨hx,hw⟩ := h
  induction hw with
  | refl =>
    refine ⟨Path.refl (center x),?_⟩
    rintro z ⟨t,rfl⟩
    exact exterior_closedBall_half hx (mem_closedBall_self (by norm_num))
  | @tail a b hprev he ih =>
    obtain ⟨p,hp⟩ := ih
    have ha := Walk.target_mem (show Walk Uᶜ x a from ⟨hx,hprev⟩)
    let q := Path.segment (center a) (center b)
    have hq : range q ⊆ (tileRegion U)ᶜ := adjacent_exterior_segment ha he.2 he.1
    refine ⟨p.trans q,?_⟩
    rw [Path.trans_range]
    exact union_subset hp hq

theorem Domain.exteriorPath {U : Set Site} (hU : Domain U) {x : Site} (hx : x ∉ U) (R : ℝ) :
    ∃ y : ℂ, R < ‖y‖ ∧ ∃ p : Path (center x) y, range p ⊆ (tileRegion U)ᶜ := by
  obtain ⟨y,w,hw⟩ := hU.2.2.2 x hx R
  exact ⟨center y,by rwa [center_norm],complementaryWalk_path w⟩

end
end KiwiLean.R398.Arm
