import KiwiLean.R406.PhaseDensity
import KiwiLean.R406.Quantized
import KiwiLean.R406.CountPower

/-! Tonelli applied to individual crossings turns the quantized phases
into an exact convolution law with uniformly bounded rounding error. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set MeasureTheory Real Filter
open scoped ENNReal Topology ComplexConjugate

namespace Quantized
variable {E : ℕ → ℝ} (p : Quantized E)
include p

theorem integral_count (s : ℝ) :
    average phaseDensity (count E) s = phaseIndex E s := by
  let f (i : ℕ) := (Ici (log (E i)-s)).indicator phaseDensity
  have int (i : ℕ) : Integrable (f i) := phaseDensity_kernel.integrable.indicator measurableSet_Ici
  have J (i : ℕ) : (∫ t, f i t) = phase (exp s / E i) / (2 * π) := by
    unfold f
    rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,phaseDensity_tail,
      neg_sub,exp_sub,exp_log (p.pos i)]
  have P (i : ℕ) (t : ℝ) : 0 ≤ f i t :=
    indicator_nonneg (fun x _ => (phaseDensity_pos x).le) t
  have H : Summable (fun i => ∫ t, ‖f i t‖) := by
    simp only [norm_eq_abs,abs_of_nonneg (P _ _),J]
    exact (phase_summable p.pos p.sum (exp s)).div_const _
  have B := (hasSum_integral_of_summable_integral_norm int H).tsum_eq
  have T (t : ℝ) : phaseDensity t * count E (s+t) = ∑' i, f i t := by
    rw [count,←tsum_mul_left]
    apply tsum_congr
    intro i
    have e : E i ≤ exp (s+t) ↔ t ∈ Ici (log (E i)-s) := by
      rw [←log_le_iff_le_exp (p.pos i),mem_Ici,sub_le_iff_le_add,add_comm]
    unfold f
    simp only [Set.indicator,e]
    split <;> simp
  simp only [J] at B
  unfold average phaseIndex
  simp only [T]
  rw [←B,tsum_div_const]

theorem staircase : Staircase phaseDensity (count E) := by
  refine ⟨phaseDensity_kernel,?_,p.count_mono,?_,?_,?_⟩
  · intro s
    exact tsum_nonneg fun i => by split <;> norm_num
  · exact ⟨log (E 0),by simp [p.count_zero]⟩
  · intro s
    by_contra e
    have H := p.integral_count s
    unfold average at H
    rw [integral_undef e] at H
    exact (p.index_pos s).ne H
  · intro s
    rw [p.integral_count]
    exact p.error s

theorem asymptotic :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ UnitMoment phaseDensity b ∧
      ∀ s, |count E s - C * exp (b*s)| ≤ 5/7 := p.staircase.power

#print axioms asymptotic
end Quantized
end KiwiLean.R406
