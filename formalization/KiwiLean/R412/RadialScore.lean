import KiwiLean.R412.CoarseProjection

/-!
# R412 §§3,6: radial flattening and ordered clock contributions

The radial coordinate is exactly TREE-HOST (2), with both ends
flattened by ten units. Reversal includes short edges where the
flattened length vanishes. The order hypothesis for the non-radial
terms is needed only for a pair of well-separated projections.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Coarse

def radial (D m r : ℝ) := min (max 0 (r/D-10)) (max 0 (m/D-20))

variable {r s D m T : ℝ}

theorem radial_nonneg (D m r : ℝ) : 0 ≤ radial D m r :=
  le_min (le_max_left _ _) (le_max_left _ _)

theorem radial_bounds (hD : 0 < D) (hr : 0 ≤ r) (hm : r ≤ m) :
    r/D-20 ≤ radial D m r ∧ radial D m r ≤ r/D := by
  have hh := div_le_div_of_nonneg_right hm hD.le
  exact ⟨le_min (le_max_of_le_right (by linarith)) (le_max_of_le_right (by linarith)),
    min_le_of_left_le (max_le (div_nonneg hr hD.le) (by linarith))⟩

theorem radial_flat (D m : ℝ) (hr : r/D ≤ 10) : radial D m r = 0 := by
  unfold radial
  rw [max_eq_left (show r/D-10 ≤ 0 by linarith),min_eq_left (le_max_left _ _)]

theorem radial_reverse (D m r : ℝ) :
    radial D m (m-r) = max 0 (m/D-20) - radial D m r := by
  unfold radial
  rw [sub_div]
  rcases le_total (m/D) 20 with h|h
  · rw [max_eq_left (show m/D-20 ≤ 0 by linarith),
      min_eq_right (le_max_left _ _),min_eq_right (le_max_left _ _),sub_zero]
  rw [max_eq_right (show 0 ≤ m/D-20 by linarith)]
  rcases le_total (r/D) 10 with hr|hr
  · rw [max_eq_left (show r/D-10 ≤ 0 by linarith),
      min_eq_left (show 0 ≤ m/D-20 by linarith),
      min_eq_right (le_max_of_le_right (by linarith)),sub_zero]
  rw [max_eq_right (show 0 ≤ r/D-10 by linarith)]
  rcases le_total (r/D-10) (m/D-20) with hs|hs
  · rw [min_eq_left hs,max_eq_right (show 0 ≤ m/D-r/D-10 by linarith),
      min_eq_left (by linarith)]
    ring
  rw [min_eq_right hs,max_eq_left (show m/D-r/D-10 ≤ 0 by linarith),
    min_eq_left (by linarith),sub_self]

theorem radial_mono (hD : 0 < D) (h : r ≤ s) (m : ℝ) :
    radial D m r ≤ radial D m s := by
  unfold radial
  gcongr

theorem radial_lipschitz (hD : 1 ≤ D) (m r s : ℝ) :
    |radial D m r - radial D m s| ≤ |r-s| := by
  have hD' : 0 < D := by linarith
  have go (r s : ℝ) : radial D m r ≤ radial D m s + |r-s| := by
    have hh : r/D - s/D ≤ |r-s| := by
      rw [← sub_div]
      exact (div_le_iff₀ hD').mpr (le_trans (le_abs_self _)
        (le_mul_of_one_le_right (abs_nonneg _) hD))
    have ht := abs_nonneg (r-s)
    unfold radial
    rw [← min_add_add_right]
    refine le_min (min_le_of_left_le ?_) (min_le_of_right_le (by linarith))
    exact max_le (by linarith [le_max_left (0:ℝ) (s/D-10)])
      (by linarith [le_max_right (0:ℝ) (s/D-10)])
  have h := go s r
  rw [abs_sub_comm] at h
  exact abs_le.mpr ⟨by linarith,by linarith [go r s]⟩

def score (D m r T p : ℝ) := T * radial D m r + p

theorem score_rise (hD : 0 < D) (hT : 0 ≤ T) (hr : 0 ≤ r) (hrs : r ≤ s)
    (hm : s ≤ m) {p q : ℝ} (hp : p ≤ q) :
    T*((s-r)/D-20) ≤ score D m s T q - score D m r T p := by
  have hh : (s-r)/D-20 ≤ radial D m s - radial D m r := by
    rw [sub_div]
    linarith [(radial_bounds hD hr (hrs.trans hm)).2,
      (radial_bounds hD (hr.trans hrs) hm).1]
  unfold score
  linarith [mul_le_mul_of_nonneg_left hh hT]

end KiwiLean.R412.Coarse
