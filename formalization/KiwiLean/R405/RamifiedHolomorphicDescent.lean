import KiwiLean.R405.AnalyticGermFamily
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.Deriv.Star

/-! # Descent of holomorphic and antiholomorphic maps through normalized power charts
The derivative of the original sheet parameter *may vanish*. Away from its
branch point one uses local analytic inverses. At the branch point continuity
and the genuine removable singularity theorem finish the descent. -/
namespace KiwiLean.R405
open Set Filter Function Topology Complex
open scoped ComplexConjugate

theorem analytic_of_power_read {b : ℕ} (hb : 0<b) {F : ℂ → ℂ}
    (hF : AnalyticAt ℂ (fun z : ℂ => F (z^b)) 0) : AnalyticAt ℂ F 0 := by
  let p (z : ℂ) := z^b
  have hp0 : p 0=0 := zero_pow hb.ne'
  have hc : ContinuousAt F 0 := by
    change Filter.map F (𝓝 0) ≤ 𝓝 (F 0)
    rw [← power_nhds_zero hb,Filter.map_map]
    change Tendsto (fun z : ℂ => F (z^b)) (𝓝 0) (𝓝 (F 0))
    simpa only [zero_pow hb.ne'] using hF.continuousAt.tendsto
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ hc
  apply eventually_nhdsWithin_iff.mpr
  rw [← power_nhds_zero hb]
  change ∀ᶠ z : ℂ in 𝓝 0, p z∈({0}:Set ℂ)ᶜ → DifferentiableAt ℂ F (p z)
  filter_upwards [hF.eventually_analyticAt] with z hz
  intro hn
  have hzn : z≠0 := by rintro rfl; exact hn hp0
  have hd : deriv p z ≠ 0 := by
    rw [show p=(fun w : ℂ => w^b) from rfl,deriv_pow_field]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hb.ne') (pow_ne_zero _ hzn)
  have ha : AnalyticAt ℂ p z := by dsimp [p]; fun_prop
  exact ((analyticAt_comp_iff_of_deriv_ne_zero ha hd).mp hz).differentiableAt

/-- This covers an arbitrary ramification order and arbitrary unramified source
coordinate. In a genuine surface chart the first hypothesis comes from the
actual anti/holomorphic operation on the original sheet, not from an assumed
derivative for the descended map. -/
theorem analytic_of_ramified_read {u F : ℂ → ℂ} {b : ℕ} (hb : 0<b)
    (hu : AnalyticAt ℂ u 0) (hud : deriv u 0≠0) (hu0 : u 0=0)
    (h : AnalyticAt ℂ (fun z => F ((u z)^b)) 0) : AnalyticAt ℂ F 0 := by
  have H := (analyticAt_comp_iff_of_deriv_ne_zero (g := fun w : ℂ => F (w^b)) hu hud).mp h
  exact analytic_of_power_read hb (hu0 ▸ H)

theorem antiholomorphic_of_ramified_read {u F : ℂ → ℂ} {b : ℕ} (hb : 0<b)
    (hu : AnalyticAt ℂ u 0) (hud : deriv u 0≠0) (hu0 : u 0=0)
    (h : AnalyticAt ℂ (fun z => conj (F ((u z)^b))) 0) :
    AnalyticAt ℂ (fun z => conj (F z)) 0 :=
  analytic_of_ramified_read hb hu hud hu0 h

#print axioms analytic_of_ramified_read
#print axioms antiholomorphic_of_ramified_read
end KiwiLean.R405
