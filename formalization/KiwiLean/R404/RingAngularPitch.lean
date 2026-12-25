import KiwiLean.R404.RingDyadicGridGeometry
/-! The patch length is fixed before the refinement level or the fine mesh. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Real
def rowPitch (w:ℝ)(k:ℕ):ℝ:=w/(2:ℝ)^k
theorem pitch_twice (w:ℝ)(k:ℕ): 2*rowPitch w (k+1)=rowPitch w k:=by
  unfold rowPitch
  rw [pow_succ]
  field_simp
theorem mark_in_patch {w:ℝ}(wp:0≤w)(a:ℝ){j k:ℕ}(idx:j<2^k):
    gridMark a (rowPitch w k) j∈Icc a (a+w):=by
  have den:0<(2:ℝ)^k:=pow_pos (by norm_num) _
  have small:(j:ℝ)+1≤(2:ℝ)^k:=by exact_mod_cast (show j+1≤2^k from idx)
  have nonneg:0≤rowPitch w k:=div_nonneg wp den.le
  have bound:(j:ℝ)+1/2≤(2:ℝ)^k:=by linarith
  have upper:=mul_le_mul_of_nonneg_right bound nonneg
  have cap:(2:ℝ)^k*rowPitch w k=w:=by unfold rowPitch;field_simp
  rw [cap] at upper
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (by positivity) nonneg)
  exact add_le_add (le_refl a) upper
theorem pitch_le {w:ℝ}(wp:0≤w)(k:ℕ):rowPitch w k≤w:=by
  apply div_le_self wp
  exact one_le_pow₀ (by norm_num) (n:=k)
#print axioms pitch_twice
#print axioms mark_in_patch
#print axioms pitch_le
end KiwiLean.R404.RingTransfer
