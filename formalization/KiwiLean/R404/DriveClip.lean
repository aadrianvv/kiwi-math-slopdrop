import KiwiLean.R404.DriveRates

/-! Radially truncate the vector field outside the compact disk used
for a terminal value problem. The truncation is globally Lipschitz. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

def scale (r : ℝ) (z : ℂ) := max r ‖z‖
def clip (r : ℝ) (z : ℂ) := ((r / scale r z : ℝ) : ℂ)*z

variable {x y : ℂ} {r : ℝ}

theorem scale_pos (rp : 0 < r) (z : ℂ) : 0 < scale r z := rp.trans_le (le_max_left _ _)
theorem scale_ge (r : ℝ) (z : ℂ) : ‖z‖ ≤ scale r z := le_max_right _ _

theorem clip_id (rp : 0 < r) (le : ‖x‖ ≤ r) : clip r x = x := by
  simp [clip,scale,max_eq_left le,rp.ne']

theorem clip_le (rp : 0 < r) (x : ℂ) : ‖clip r x‖ ≤ r := by
  have p := scale_pos rp x
  rw [clip,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left (scale_ge r x) (by positivity : 0 ≤ r / scale r x)).trans_eq
    (div_mul_cancel₀ _ p.ne')

theorem scale_gap (r : ℝ) (x y : ℂ) : |scale r x-scale r y| ≤ ‖x-y‖ := by
  have use (x y : ℂ) : scale r x ≤ ‖x-y‖ + scale r y := by
    refine max_le ?_ ?_
    · exact (le_max_left _ _).trans (le_add_of_nonneg_left (norm_nonneg _))
    exact (sub_le_iff_le_add.mp (norm_sub_norm_le x y)).trans
      (add_le_add le_rfl (scale_ge _ _))
  rw [abs_le]
  have h := use y x
  rw [norm_sub_rev] at h
  constructor <;> linarith [use x y]

theorem clip_lip (rp : 0 < r) (x y : ℂ) :
    ‖clip r x-clip r y‖ ≤ 2*‖x-y‖ := by
  have p := scale_pos rp x
  have q := scale_pos rp y
  have eq : (scale r x : ℂ)*(clip r x-clip r y) =
      (r:ℂ)*(x-y) + ((scale r y - scale r x : ℝ):ℂ)*clip r y := by
    unfold clip
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr p.ne',Complex.ofReal_ne_zero.mpr q.ne']
    ring
  have h := (congrArg norm eq).trans_le (norm_add_le ..)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,norm_mul,norm_mul,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos rp,
    abs_sub_comm] at h
  apply le_of_mul_le_mul_left _ p
  refine h.trans ((add_le_add le_rfl
    (mul_le_mul (scale_gap r x y) (clip_le rp y) (norm_nonneg _) (norm_nonneg _))).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right (show r ≤ scale r x from le_max_left _ _)
    (norm_nonneg (x-y))]

#print axioms clip_lip

end
end KiwiLean.R404.Triangular.Drive
