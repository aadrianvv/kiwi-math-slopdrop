import KiwiLean.R404.QuadPosts

/-! The intersection of two anchored horizontal tests uses
the smaller height, west cutoff and east cutoff separately. The
identity holds before taking probabilities, including when those
three minima come from different observations. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

theorem cap_min (s : ℕ) (h l r g u v : ℤ) :
    (fun x => min (cap s h l r x) (cap s g u v x)) =
      cap s (min h g) (min l u) (min r v) := by
  ext x
  unfold cap
  split
  · rfl
  split
  · omega
  rfl

theorem posts_min {s : ℕ} {b h g : ℤ} (big : 1 < s) (low : -(3*(s:ℤ)) < b)
    (high : h ≤ 3*(s:ℤ)) (top : g ≤ 3*(s:ℤ)) (l r u v : ℤ) :
    posts s b h l r ∩ posts s b g u v = posts s b (min h g) (min l u) (min r v) := by
  ext ω
  rw [mem_inter_iff,wired_post big low high,wired_post big low top,
    wired_post big low ((min_le_left h g).trans high),← mem_inter_iff,roof_min (by omega),cap_min]

#print axioms posts_min

end
end KiwiLean.R404.Triangular.QuadLimit
