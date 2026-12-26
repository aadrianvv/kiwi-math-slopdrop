import KiwiLean.R406.OrderExit

/-! Transfer from the Schottky estimate on the central ray to the global
order bound. No symmetry of the function is needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

theorem order_of_eventual {g : ℂ → ℂ} {a ρ : ℝ} (entire : Differentiable ℂ g)
    (axis : ∀ z, g z = 0 → ∃ t : ℝ, 0 ≤ t ∧ z = t)
    (pair : ∀ z, g z = 1 → ∃ t : ℝ, 0 ≤ t ∧ (z = rot a*t ∨ z = rot (-a)*t))
    (ha : Transfer.Wide a) (fin : ∃ c : ℝ, 0 < c ∧ OrderAtMost g c) (rp : 0 < ρ)
    (central : ∀ c : ℝ, ρ < c → ∃ B : ℝ, 0 < B ∧
      ∀ᶠ x : ℝ in atTop, |log ‖g (-(exp x:ℂ))‖| ≤ B * exp (c*x)) :
    OrderAtMost g ρ := by
  intro c hc
  by_contra! h
  obtain ⟨B,bp,H⟩ := central c hc
  obtain ⟨S⟩ := Transfer.blowup entire axis pair ha fin (rp.trans hc) bp H h
  exact S.impossible

theorem order_of_central {g : ℂ → ℂ} {a : ℝ} (entire : Differentiable ℂ g)
    (axis : ∀ z, g z = 0 → ∃ t : ℝ, 0 ≤ t ∧ z = t)
    (pair : ∀ z, g z = 1 → ∃ t : ℝ, 0 ≤ t ∧ (z = rot a*t ∨ z = rot (-a)*t))
    (ha : OpenGap a) (fin : ∃ c : ℝ, 0 < c ∧ OrderAtMost g c)
    (central : ∀ c : ℝ, sectorOrder a < c → ∃ B : ℝ, 0 < B ∧
      ∀ x : ℝ, 0 ≤ x → |log ‖g (-(exp x:ℂ))‖| ≤ B * exp (c*x)) :
    OrderAtMost g (sectorOrder a) := by
  apply order_of_eventual entire axis pair ⟨ha.lo,by linarith [ha.hi,pi_pos]⟩ fin ha.order_pos
  intro c hc
  obtain ⟨B,bp,H⟩ := central c hc
  exact ⟨B,bp,(eventually_ge_atTop 0).mono H⟩

#print axioms order_of_central

end KiwiLean.R406
