import KiwiLean.R412.HostVariables

/-!
# R412: the signed clock witness

The signed clipped projection is monotone. Dividing by s before
clipping gives both the edge jump with constant one and the LP
comparison with twice the capped distance. Interior signed values
admit the explicit inverse a+s q even when the extremes are clipped.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Adaptive

def signed (s a x : ℝ) := max (min ((x-a)/s) 1) (-1)

variable {s a x y q : ℝ}

theorem signed_range (s a x : ℝ) : signed s a x ∈ Set.Icc (-1) 1 :=
  ⟨le_max_right ..,max_le (min_le_right ..) (by norm_num)⟩

theorem signed_mono (hs : 0 < s) (a : ℝ) : Monotone (signed s a) :=
  fun _ _ h => max_le_max (min_le_min (div_le_div_of_nonneg_right
    (sub_le_sub_right h _) hs.le) le_rfl) le_rfl

theorem signed_left (hs : 0 < s) (hx : x ≤ a) :
    signed s a x = -scaled s |a-x| := by
  rw [signed,scaled,abs_of_nonneg (sub_nonneg.mpr hx),
    min_eq_left ((div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hs.le).trans zero_le_one),
    ← max_neg_neg,max_comm,← neg_div,neg_sub]

theorem signed_right (hs : 0 < s) (hx : a ≤ x) :
    signed s a x = scaled s |a-x| := by
  rw [signed,scaled,abs_of_nonpos (sub_nonpos.mpr hx),neg_sub,
    max_eq_left (le_min ((show -1 ≤ (0:ℝ) by norm_num).trans
      (div_nonneg (sub_nonneg.mpr hx) hs.le)) (by norm_num)),min_comm]

theorem signed_abs (hs : 0 < s) (a x : ℝ) :
    |signed s a x| = scaled s |a-x| := by
  rcases le_total x a with h|h
  · rw [signed_left hs h,abs_neg,abs_of_nonneg (scaled_nonneg hs (abs_nonneg _))]
  · rw [signed_right hs h,abs_of_nonneg (scaled_nonneg hs (abs_nonneg _))]

private theorem min_lip (a b : ℝ) : |min a 1 - min b 1| ≤ |a-b| := by
  have hh := abs_max_sub_max_le_abs (-a) (-b) (-1)
  rwa [max_neg_neg,max_neg_neg,neg_sub_neg,abs_sub_comm,neg_sub_neg,abs_sub_comm b] at hh

theorem signed_lip (hs : 0 < s) (a x y : ℝ) :
    |signed s a x - signed s a y| ≤ |x-y|/s := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ((min_lip _ _).trans ?_)
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hs]

theorem signed_jump (hs : 0 < s) (a x y : ℝ) :
    |signed s a x - signed s a y| ≤ 2*scaled s |x-y| := by
  rw [scaled,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  refine le_min ?_ ((signed_lip hs ..).trans ?_)
  · have hx := signed_range s a x
    have hy := signed_range s a y
    exact abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
  · linarith [div_nonneg (abs_nonneg (x-y)) hs.le]

theorem signed_cross (hs : 0 < s) (hl : signed s a x < q) (hr : q < signed s a y) :
    x < a+s*q ∧ a+s*q < y := by
  obtain ⟨h,h'⟩ := max_lt_iff.mp hl
  have hq := hr.trans_le (signed_range s a y).2
  have hx := (lt_div_iff₀' hs).mp ((lt_min_iff.mp ((lt_max_iff.mp hr).resolve_right
    h'.not_gt)).1)
  have hy := (div_lt_iff₀' hs).mp ((min_lt_iff.mp h).resolve_right hq.not_gt)
  constructor <;> linarith

end KiwiLean.R412.Adaptive
