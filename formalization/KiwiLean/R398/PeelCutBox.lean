import KiwiLean.R398.PeelCutWalk

/-!
# Putting the deterministic bottleneck in a single lattice box

Choose one nearby site for the entire crosscut. The integer boxes
are fixed before seeing a walk or the colors, and can be separated
by any requested factor.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace Crosscut
open MeasureTheory

theorem site_norm (s : Site) : (siteRadius s : ℝ) ≤ 2*euclideanRadius s ∧
    euclideanRadius s ≤ 2*(siteRadius s : ℝ) := by
  have cast (n : ℤ) : (n.natAbs : ℝ) = |(n:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  have r : (siteRadius s : ℝ) = max |(s.1:ℝ)| |(s.2:ℝ)| := by
    rw [siteRadius,Nat.cast_max,cast,cast]
  have np : 0 ≤ euclideanRadius s := norm_nonneg _
  have x := sq_nonneg (s.1:ℝ)
  have y := sq_nonneg (s.2:ℝ)
  have p := sq_nonneg ((s.1:ℝ)+s.2)
  have q := sq_nonneg ((s.1:ℝ)-s.2)
  constructor
  · rw [r,max_le_iff]
    constructor <;> rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs] <;>
      linarith only [x,y,p,euclideanRadius_sq s]
  · have l := pow_le_pow_left₀ (abs_nonneg (s.1:ℝ))
      (show |(s.1:ℝ)| ≤ (siteRadius s : ℝ) by rw [r];exact le_max_left _ _) 2
    have h := pow_le_pow_left₀ (abs_nonneg (s.2:ℝ))
      (show |(s.2:ℝ)| ≤ (siteRadius s : ℝ) by rw [r];exact le_max_right _ _) 2
    rw [sq_abs] at l h
    rw [← sq_le_sq₀ np (by positivity)]
    linarith only [l,h,q,euclideanRadius_sq s,x,y]

theorem to_box {x y : Site} {n : ℕ} (le : 2*dist (center x) (center y) ≤ (n:ℝ)) :
    x ∈ boxAround y n := by
  rw [center_diff] at le
  exact_mod_cast ((site_norm (x-y)).1.trans le : (siteRadius (x-y):ℝ) ≤ (n:ℝ))

theorem from_box {x y : Site} {n : ℕ} (mem : x ∈ boxAround y n) :
    dist (center x) (center y) ≤ 2*(n:ℝ) := by
  rw [center_diff]
  exact (site_norm (x-y)).2.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast (show siteRadius (x-y) ≤ n from mem)) (by norm_num))

theorem scales {K : ℕ} (kp : 1 ≤ K) {d : ℝ} (big : 20000*(K:ℝ) ≤ d) :
    ∃ a b : ℕ, 20 ≤ a ∧ K*a ≤ b ∧ 2*(tolerance K*d+2) ≤ (a:ℝ) ∧ 2*(b:ℝ) ≤ d/4 := by
  have one : 1 ≤ (K:ℝ) := by exact_mod_cast kp
  have pos : 0 < (K:ℝ) := zero_lt_one.trans_le one
  have dp : 0 < d := by linarith only [one,big]
  let a := ⌈4*(tolerance K*d)⌉₊
  let b := ⌊d/8⌋₊
  have low : 20 ≤ tolerance K*d := by
    rw [tolerance,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [big]
  have left : 4*(tolerance K*d) ≤ (a:ℝ) := Nat.le_ceil _
  have right : (a:ℝ) < 4*(tolerance K*d)+1 :=
    Nat.ceil_lt_add_one (by linarith only [low])
  have le : 20 ≤ a := by
    exact_mod_cast (show (20:ℝ) ≤ (a:ℝ) by linarith only [left,low])
  have ratio : K*a ≤ b := by
    apply Nat.le_floor
    rw [Nat.cast_mul]
    have eq : (K:ℝ)*(4*(tolerance K*d)+1) = d/250 + K := by
      unfold tolerance;field_simp;ring
    exact (mul_le_mul_of_nonneg_left right.le pos.le).trans (by linarith only [eq,big,dp])
  exact ⟨a,b,le,ratio,by linarith only [left,low],
    by unfold b;linarith only [Nat.floor_le (show 0 ≤ d/8 by positivity)]⟩


end Crosscut
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
