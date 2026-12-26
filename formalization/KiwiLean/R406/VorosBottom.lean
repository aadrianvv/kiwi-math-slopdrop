import KiwiLean.R406.VorosBranch

/-! At the upper edge the second branch gains pi for each root strictly below the current radius. A root at the radius contributes between zero and pi. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Voros


open Scaling

theorem bottom_value {w : ℂ} (e : w.im = α) (r : ℝ) :
    atom (-α) r w = ↑(1-exp w.re/r : ℝ) := by
  rw [atom_form,e,neg_add_cancel,rot_zero,one_mul,Complex.ofReal_sub,Complex.ofReal_one]

theorem bottom_ge {w : ℂ} (e : w.im = α) {r : ℝ} (p : 0 < r) (h : r < exp w.re) :
    Tendsto (fun z => (Complex.log (atom (-α) r z)).im) (𝓝[strip α] w) (𝓝 π) := by
  have B : 0 < (-(atom (-α) r w)).re := by
    rw [bottom_value e,Complex.neg_re,Complex.ofReal_re]
    linarith [(one_lt_div p).mpr h]
  have C := (Complex.continuous_im.tendsto _).comp ((atom_diff (-α) r w).neg.clog (Or.inl B)).continuousAt
  have k : (Complex.log (-atom (-α) r w)).im = 0 := by
    rw [Complex.log_im,Complex.arg_eq_zero_iff]
    exact ⟨B.le,by rw [bottom_value e,Complex.neg_im,Complex.ofReal_im,neg_zero]⟩
  have D := (C.mono_left (nhdsWithin_le_nhds (s:=strip α))).add_const π
  simp only [Function.comp_apply,Pi.neg_apply,k,zero_add] at D
  refine D.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  change (Complex.log (-atom (-α) r z)).im + π = _
  rw [Complex.log_im,Complex.arg_neg_eq_arg_sub_pi_of_im_pos (atom_bottom p hz),
    sub_add_cancel,Complex.log_im]

theorem bottom_tail {Y : ℕ → ℝ} (p : ∀ i, 0 < Y i) (s : Summable (fun i => (Y i)⁻¹))
    {w : ℂ} (e : w.im = α) (h : ∀ i, exp w.re < Y i) :
    Tendsto (fun z => (branch (-α) Y z).im) (𝓝 w) (𝓝 0) := by
  have B (i : ℕ) : 0 < (atom (-α) (Y i) w).re := by
    rw [bottom_value e,Complex.ofReal_re]
    exact sub_pos.mpr ((div_lt_one (p i)).mpr (h i))
  have D := branch_diff p s (-α) w (fun i => Or.inl (B i))
  have M := Complex.hasSum_im (log_sum p s (-α) w).hasSum
  have C : (branch (-α) Y w).im = 0 := by
    apply M.unique
    refine hasSum_zero.congr_fun fun i => ?_
    rw [Complex.log_im,Complex.arg_eq_zero_iff]
    exact ⟨(B i).le,by rw [bottom_value e,Complex.ofReal_im]⟩
  rw [←C]
  exact (Complex.continuous_im.tendsto _).comp D.continuousAt

end Voros
end KiwiLean.R406
