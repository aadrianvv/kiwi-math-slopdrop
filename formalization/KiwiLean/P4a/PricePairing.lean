import KiwiLean.P4a.KernelPrice
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! Pair the projected weight against the killed transition acting on
the constant one function. All endpoint densities are start-first. -/
namespace KiwiLean.P4a
open Set MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {S : Type} [MeasurableSpace S] {ν : Measure S} [IsFiniteMeasure ν]
    {K : S × S → ℝ}

/-- The terminal observable on the restricted state measure. -/
def terminalOne (ν : Measure S) [IsFiniteMeasure ν] : Lp ℝ 2 ν :=
  (memLp_const (μ := ν) (p := 2) (1 : ℝ)).toLp (fun _ ↦ 1)

theorem terminalOne_ae (ν : Measure S) [IsFiniteMeasure ν] :
    ∀ᵐ x ∂ν, terminalOne ν x = 1 :=
  (memLp_const (μ := ν) (p := 2) (1 : ℝ)).coeFn_toLp

theorem terminalOne_ne {h : Lp ℝ 2 ν} (hh : h ≠ 0) : terminalOne ν ≠ 0 := by
  intro he
  have ha := terminalOne_ae ν
  rw [he] at ha
  apply hh
  apply Lp.ext
  filter_upwards [ha,Lp.coeFn_zero (μ := ν) (E := ℝ) (p := 2)] with x hx hx'
  change (0 : Lp ℝ 2 ν) x = 0 at hx'
  exact False.elim (zero_ne_one (hx'.symm.trans hx))

theorem price_one_ae (h₂ : MemLp K 2 (ν.prod ν))
    (h₀ : ∀ᵐ z ∂ν.prod ν, 0 ≤ K z)
    {v : Lp ℝ 2 ν}
    (hv : ∀ᵐ x ∂ν, v x = ∫ y, K (x,y) * terminalOne ν y ∂ν) :
    ∀ᵐ x ∂ν, 0 ≤ v x ∧ price ν K (fun _ ↦ 1) x = ENNReal.ofReal (v x) := by
  filter_upwards [hv,(h₂.integrable (by norm_num)).prod_right_ae,Measure.ae_ae_of_ae_prod h₀]
    with x hx hi hn
  have he : v x = ∫ y, K (x,y) ∂ν := by
    rw [hx]
    apply integral_congr_ae
    filter_upwards [terminalOne_ae ν] with y hy
    rw [hy,mul_one]
  rw [he]
  refine ⟨integral_nonneg_of_ae hn,?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi hn]
  simp [price]

theorem price_pairing (h₂ : MemLp K 2 (ν.prod ν))
    (h₀ : ∀ᵐ z ∂ν.prod ν, 0 ≤ K z)
    {h v : Lp ℝ 2 ν} (hh : ∀ᵐ x ∂ν, 0 ≤ h x)
    (hv : ∀ᵐ x ∂ν, v x = ∫ y, K (x,y) * terminalOne ν y ∂ν) :
    (∫⁻ x, ENNReal.ofReal (h x) * price ν K (fun _ ↦ 1) x ∂ν).toReal = ⟪h,v⟫ := by
  have ha := price_one_ae h₂ h₀ hv
  rw [L2.inner_def,integral_eq_lintegral_of_nonneg_ae _ (L2.integrable_inner h v).1]
  · apply congrArg ENNReal.toReal
    apply lintegral_congr_ae
    filter_upwards [hh,ha] with x hx hx'
    rw [hx'.2,Real.inner_apply,ENNReal.ofReal_mul hx]
  · filter_upwards [hh,ha] with x hx hx'
    rw [Real.inner_apply]
    exact mul_nonneg hx hx'.1

#print axioms terminalOne_ne
#print axioms price_one_ae
#print axioms price_pairing
end
end KiwiLean.P4a
