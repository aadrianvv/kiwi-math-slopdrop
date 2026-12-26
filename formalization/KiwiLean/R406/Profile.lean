import KiwiLean.R406.KernelUnique

/-! A direct one-dimensional harmonic classification for the phase kernel. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set MeasureTheory Real Filter
open scoped ENNReal Topology ComplexConjugate

namespace Profile
variable {k F : ℝ → ℝ} (p : Profile k F)
include p

theorem peak_zero : peak F 0 = 1 := by simpa using p.peak_nat 0 0

theorem slope_right : 0 ≤ slope F 1 := by
  rw [slope,one_mul]
  exact log_nonneg (p.peak_zero.symm.trans_le (p.peak_mono zero_le_one))

theorem slope_left : 0 ≤ slope F (-1) := by
  rw [slope,neg_one_mul]
  exact neg_nonneg.mpr (log_nonpos (p.peak_pos _).le
    ((p.peak_mono (neg_nonpos.mpr zero_le_one)).trans_eq p.peak_zero))

theorem common_slope : slope F 1 = slope F (-1) :=
  (p.slope_unit (.inl rfl)).unique (p.slope_unit (.inr rfl)) p.kernel
    p.slope_right p.slope_left

theorem peak_eq (t : ℝ) : peak F t = exp (slope F 1 * t) := by
  rcases le_total 0 t with ht | ht
  · simpa only [slope,mul_one,one_mul] using p.peak_exponential (.inl rfl) ht
  · rw [p.common_slope]
    simpa [slope,mul_neg,neg_mul] using p.peak_exponential (.inr rfl) (neg_nonneg.mpr ht)

theorem value (t : ℝ) : F t = F 0 * exp (slope F 1 * t) := by
  have B := (div_le_iff₀ (p.pos 0)).mp (p.ratio_le t 0)
  rw [zero_add,p.peak_eq,mul_comm] at B
  have D := (div_le_iff₀ (p.pos t)).mp (p.ratio_le (-t) t)
  rw [add_neg_cancel,p.peak_eq,mul_neg,exp_neg,inv_mul_eq_div] at D
  exact le_antisymm B ((le_div_iff₀ (exp_pos _)).mp D)

theorem exponential :
    ∃ b : ℝ, 0 < b ∧ UnitMoment k b ∧ ∀ t, F t = F 0 * exp (b*t) := by
  have H := p.slope_unit (.inl rfl)
  exact ⟨_,lt_of_le_of_ne p.slope_right (H.nonzero p.kernel).symm,H,p.value⟩

end Profile
end KiwiLean.R406
