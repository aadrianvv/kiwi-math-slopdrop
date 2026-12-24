import KiwiLean.P5e.WedgeAngle
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The real part of the principal power, extended by zero across
the forbidden wedge, is continuous everywhere and harmonic on the
exterior. The branch cut lies strictly inside the wedge off zero. -/
namespace KiwiLean.P5e.Wedge.Aperture
open Filter Set Real InnerProductSpace
open scoped Topology
noncomputable section

variable (a : Aperture)

def potential (z : ℂ) : ℝ := max 0 (a.test z).re

theorem potential_pos (z : ℂ) : 0 < a.potential z ↔ z ∉ a.sector := by
  rw [potential,lt_max_iff,or_iff_right (lt_irrefl _),a.test_pos]

theorem potential_zero {z : ℂ} (hz : z ∈ a.sector) : a.potential z = 0 :=
  max_eq_left (le_of_not_gt (fun h ↦ (a.test_pos z).mp h hz))

theorem potential_continuous : Continuous a.potential := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases h : 0 ≤ z.re ∨ z.im ≠ 0
  · have hp : 0 < (a.degree : ℂ).re := by
      rw [Complex.ofReal_re]
      exact lt_trans (by norm_num) a.degree_range.1
    have hc : ContinuousAt a.test z := Complex.continuousAt_cpow_const_of_re_pos h hp
    exact continuousAt_const.sup (Complex.continuous_re.continuousAt.comp hc)
  have h₁ : z.re < 0 := lt_of_not_ge (fun ht ↦ h (Or.inl ht))
  have h₂ : z.im = 0 := not_ne_iff.mp (fun ht ↦ h (Or.inr ht))
  have hn : ‖z‖ = -z.re := by
    have h' : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h₂)
    calc
      ‖z‖ = ‖(z.re:ℂ)‖ := congrArg norm h'
      _ = -z.re := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_neg h₁]
  have hc : cos (a.α/2) < 1 := by
    rw [← cos_zero]
    exact strictAntiOn_cos (left_mem_Icc.mpr pi_pos.le)
      ⟨(half_pos a.pos).le,by linarith only [a.small,pi_pos]⟩ (half_pos a.pos)
  have ht : z.re < -cos (a.α/2) * ‖z‖ := by
    rw [hn]
    linarith only [mul_neg_of_pos_of_neg (sub_pos.mpr hc) h₁]
  have hu : {w : ℂ | w.re < -cos (a.α/2) * ‖w‖} ∈ 𝓝 z :=
    (isOpen_lt Complex.continuous_re (continuous_const.mul continuous_norm)).mem_nhds ht
  apply (continuousAt_const (y := (0:ℝ))).congr
  filter_upwards [hu] with w hw
  exact (a.potential_zero (le_of_lt hw)).symm

theorem test_smul {r : ℝ} (hr : 0 < r) (z : ℂ) :
    a.test (r • z) = ((r ^ a.degree : ℝ) : ℂ) * a.test z := by
  by_cases hz : z = 0
  · have hp : 0 < a.degree := lt_trans (by norm_num) a.degree_range.1
    simp [hz,test,Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hp.ne')]
  rw [Complex.real_smul,test,test,Complex.cpow_def_of_ne_zero
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hz),
    Complex.cpow_def_of_ne_zero hz,Complex.log_ofReal_mul hr hz,add_mul,Complex.exp_add,
    Real.rpow_def_of_pos hr,Complex.ofReal_exp,Complex.ofReal_mul]

theorem potential_smul {r : ℝ} (hr : 0 < r) (z : ℂ) :
    a.potential (r • z) = r^a.degree * a.potential z := by
  rw [potential,potential,mul_max_of_nonneg _ _ (Real.rpow_pos_of_pos hr a.degree).le,
    mul_zero,a.test_smul hr,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem potential_harmonic : HarmonicOnNhd a.potential a.sectorᶜ := by
  have hs : IsOpen a.sectorᶜ :=
    (isClosed_le Complex.continuous_re (continuous_const.mul continuous_norm)).isOpen_compl
  have hh : DifferentiableOn ℂ a.test a.sectorᶜ :=
    fun z hz ↦ (a.test_diff hz).differentiableWithinAt
  intro z hz
  have he : a.potential =ᶠ[𝓝 z] fun w ↦ (a.test w).re := by
    filter_upwards [hs.mem_nhds hz] with w hw
    exact max_eq_right ((a.test_pos w).mpr hw).le
  exact (harmonicAt_congr_nhds he).mpr (hh.analyticAt (hs.mem_nhds hz)).harmonicAt_re

#print axioms potential_continuous
#print axioms potential_smul
#print axioms potential_harmonic
end
end KiwiLean.P5e.Wedge.Aperture
