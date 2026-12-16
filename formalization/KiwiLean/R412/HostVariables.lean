import KiwiLean.R412.Interpolation
import KiwiLean.R412.StarCharts

/-!
# R412: the actual sigma and chi variables

The base and collapsed distances use the same interpolation into the
original metric target. Both are pseudometrics after scaling and
capping. No comparison to an individual directional lift is used.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Adaptive

variable {X Y : Type*} [MetricSpace Y] {G : SimpleGraph X} {s : ℝ}

theorem scaled_triangle {a b c : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ≤ a+b) : scaled s c ≤ scaled s a + scaled s b := by
  by_cases h : s ≤ a
  · rw [scaled_one hs h]
    exact (min_le_left ..).trans (le_add_of_nonneg_right (scaled_nonneg hs hb))
  by_cases h' : s ≤ b
  · rw [scaled_one hs h']
    exact (min_le_left ..).trans (le_add_of_nonneg_left (scaled_nonneg hs ha))
  rw [scaled,scaled,scaled,min_eq_right ((div_le_one hs).mpr (le_of_not_ge h)),
    min_eq_right ((div_le_one hs).mpr (le_of_not_ge h')),← add_div]
  exact (min_le_right ..).trans (div_le_div_of_nonneg_right hc hs.le)

namespace Interpolation

variable (F : Interpolation G Y)

def sigma (s : ℝ) (x y : X) := scaled s (dist (F.send x) (F.send y))

def chi (s R : ℝ) (z x y : X) :=
  scaled s (collapse (F.send z) (2*R) (F.send x) (F.send y))

@[instance_reducible] def baseMetric (hs : 0 < s) : PseudoMetricSpace X where
  dist := F.sigma s
  dist_self x := by simp [sigma,scaled]
  dist_comm x y := by unfold sigma; rw [dist_comm]
  dist_triangle x y z := scaled_triangle hs dist_nonneg dist_nonneg (dist_triangle ..)

@[instance_reducible] def extraMetric (hs : 0 < s) (R : ℝ) (z : X) : PseudoMetricSpace X where
  dist := F.chi s R z
  dist_self x := by simp [chi,scaled]
  dist_comm x y := by unfold chi; rw [collapse_symm]
  dist_triangle x y w := scaled_triangle hs collapse_nonneg collapse_nonneg (collapse_triangle ..)

theorem base_edge (hs : 0 < s) {x y : X} (h : G.Adj x y) :
    F.sigma s x y ≤ 1/s :=
  (min_le_right ..).trans (div_le_div_of_nonneg_right (F.edge h) hs.le)

theorem variable_bounds (hs : 0 < s) (R : ℝ) (z x y : X) :
    0 ≤ F.chi s R z x y ∧ F.chi s R z x y ≤ F.sigma s x y ∧ F.sigma s x y ≤ 1 :=
  ⟨scaled_nonneg hs collapse_nonneg,
   min_le_min le_rfl (div_le_div_of_nonneg_right collapse_le_dist hs.le),min_le_left ..⟩

end Interpolation

end KiwiLean.R412.Adaptive
