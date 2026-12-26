import KiwiLean.R406.SecondSector

/-! The vanishing second continuant implies the pentagon equation.
Two neighboring instances in a five-cycle suffice. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

lemma omega_cube : ω ^ 2 * ω = conj ω ^ 2 := by
  rw [←rot_α,←rot_neg,sq,sq,←rot_add,←rot_add,←rot_add]
  rw [show α+α+α = (-α + -α)+2*π by unfold α;ring,rot_turn]

lemma omega_inv_fourth : conj ω ^ 2 * conj ω ^ 2 = ω := by
  rw [←rot_α,←rot_neg,sq,←rot_add,←rot_add]
  rw [show -α + -α + (-α + -α) = α - 2*π by unfold α; ring]
  exact (rot_turn (α - 2*π)).symm.trans (by rw [sub_add_cancel])

theorem pentagon_of_vanishing {g : ℂ → ℂ} (dg : Differentiable ℂ g)
    (root : ∃ z, g z = 0)
    (eq : ∀ z, g z * g (ω ^ 2 * z) * g (conj ω ^ 2 * z)
      - g (ω ^ 2 * z) - g (conj ω ^ 2 * z) + 1 = 0) : Pentagon g := by
  have K (z : ℂ) : (g (ω*z) - 1) * (g (ω*z) * g (conj ω*z) - (1 - g z)) = 0 := by
    have e := eq (ω*z)
    have f := eq (conj ω^2*z)
    rw [←mul_assoc (ω^2),omega_cube,←mul_assoc (conj ω^2),
      show conj ω ^ 2 * ω = conj ω by rw [sq,mul_assoc,conj_mul_ω,mul_one]] at e
    rw [←mul_assoc (ω^2),←mul_pow,ω_mul_conj,one_pow,one_mul,
      ←mul_assoc (conj ω^2),omega_inv_fourth] at f
    linear_combination g (ω*z)*g z * e - (g (conj ω*z)*g (ω*z)-1)*f
  obtain ⟨x,hx⟩ := root
  have d : Differentiable ℂ (fun z => g (ω*z) * g (conj ω*z)) := by fun_prop
  have e : Differentiable ℂ (fun z => 1 - g z) := by fun_prop
  have E : (fun z => g (ω*z) * g (conj ω*z)) = (fun z => 1 - g z) := by
    apply AnalyticOnNhd.eq_of_eventuallyEq (z₀ := conj ω * x)
      (fun z _ => d.analyticAt z) (fun z _ => e.analyticAt z)
    have c : Continuous (fun z => g (ω*z)) := dg.continuous.comp (continuous_const.mul continuous_id')
    have t : Tendsto (fun z => g (ω*z)) (𝓝 (conj ω * x)) (𝓝 0) := by
      simpa [←mul_assoc,hx] using c.tendsto (conj ω * x)
    filter_upwards [t.eventually (eventually_ne_nhds zero_ne_one)] with z hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp (K z)).resolve_left (sub_ne_zero.mpr hz))
  exact congrFun E

theorem SecondSector.equation {a : ℝ} {L : ℝ → ℝ} {g C J A : ℂ → ℂ}
    (S : SecondSector a L g C J A) (dg : Differentiable ℂ g) : Pentagon g := by
  obtain rfl := S.exceptional
  apply pentagon_of_vanishing dg S.first.root
  intro z
  have H := S.relation z
  rwa [S.vanish,mul_zero,rot_neg,rot_α,eq_comm] at H

#print axioms SecondSector.equation
end KiwiLean.R406
