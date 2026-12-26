import KiwiLean.R406.ShiftOrigin
import KiwiLean.R406.FactorEstimates

/-! A constant rotation makes an entire function of order below one real when all zeros lie on the nonnegative axis. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

open scoped ComplexConjugate

theorem real_rotation {ρ : ℝ} {g : ℂ → ℂ}
    (o : OrderAtMost g ρ) (rp : 0 < ρ) (rs : ρ < 1)
    (entire : Differentiable ℂ g)
    (axis : ∀ z, g z = 0 → ∃ x : ℝ, 0 ≤ x ∧ z = x)
    (many : Set.Infinite {z | g z = 0}) :
    ∃ (c : ℂ) (h : ℂ → ℂ), ‖c‖ = 1 ∧ Differentiable ℂ h ∧ OrderAtMost h ρ ∧
      (∀ z, h (conj z) = conj (h z)) ∧ ∀ z, g z = c * h z := by
  obtain ⟨E,P⟩ := shifted_product o rp rs entire axis many
  have n : g (-1) ≠ 0 := by
    intro e
    obtain ⟨x,xp,hx⟩ := axis _ e
    apply_fun Complex.re at hx
    simp at hx
    linarith
  have s (z : ℂ) : g (conj z) / g (-1) = conj (g z / g (-1)) := by
    have e := (P.prod (z+1)).map (starRingEnd ℂ) continuous_conj
    have q : HasProd (fun i => 1 - (conj z + 1)/(E i:ℂ)) (conj (g z / g (-1))) := by
      simpa [Function.comp_def] using e
    simpa using (P.prod (conj z+1)).unique q
  have q := norm_pos_iff.mpr n
  let c := g (-1) / (‖g (-1)‖:ℂ)
  let h := fun z => ↑‖g (-1)‖ * (g z / g (-1))
  refine ⟨c,h,?_,by unfold h;fun_prop,?_,?_,?_⟩
  · unfold c; rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos q,div_self q.ne']
  · intro c hc
    obtain ⟨M,mp,bd⟩ := o c hc
    refine ⟨M,mp,fun z => ?_⟩
    unfold h
    rw [norm_mul,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos q,mul_div_cancel₀ _ q.ne']
    exact bd z
  · intro z
    unfold h
    rw [s,map_mul,conj_ofReal]
  · intro z
    unfold c h
    field_simp [n,ofReal_ne_zero.mpr q.ne']

end KiwiLean.R406
