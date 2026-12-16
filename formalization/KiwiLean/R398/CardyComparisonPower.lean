import KiwiLean.R398.CardyComparison

/-!
# Power estimate from the analytic comparison data

This is the analytic conclusion of CARDY §5. No approximation to
the conformal model itself is assumed. The second exponent allows
the two interior comparisons to be weaker than the boundary estimate.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC

open Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

variable {z : Triple} {H F : ℂ → ℂ} {p B η δ s : ℝ}

theorem Comparison.output (a : Comparison z H p B η δ s) (f : Solution z F)
    (hs : s ∈ Ioc (0:ℝ) 1) :
    |p-Phi z| * ‖τ-1‖ ≤ δ + ‖H (inner s (z 2))-F (inner s (z 2))‖ +
      holderConstant*s^(1/3:ℝ) := by
  let y := 1 + ↑p*(τ-1)
  have eq : ‖y-F (direction (z 2))‖ = |p-Phi z| * ‖τ-1‖ := by
    rw [f.vertex_D,show y-(1+↑(Phi z)*(τ-1)) = ↑(p-Phi z:ℝ)*(τ-1) by
      unfold y;rw [Complex.ofReal_sub];ring,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have low : ‖y-H (inner s (z 2))‖ ≤ δ := by rw [norm_sub_rev];exact a.crossing
  rw [← eq,← dist_eq_norm,← dist_eq_norm]
  rw [← dist_eq_norm] at low
  have high := f.radial hs (z 2)
  rw [← dist_eq_norm] at high
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add low le_rfl) high))

theorem radial_power {m γ : ℝ} (one : 1 ≤ m) :
    (m^(-γ))^(1/3:ℝ) = m^(-(γ/3)) := by
  rw [← Real.rpow_mul (zero_le_one.trans one)]
  congr 1
  ring

theorem power_compare {m a b : ℝ} (one : 1 ≤ m) (ab : a ≤ b) : m^(-b) ≤ m^(-a) :=
  Real.rpow_le_rpow_of_exponent_le one (neg_le_neg ab)

theorem comparison_power {α ξ γ C B : ℝ}
    (gp : 0 < γ) (slack : γ < α) (xp : 0 < ξ) (cp : 0 < C) (bp : 0 ≤ B) :
    ∃ K β : ℝ, 0 < K ∧ 0 < β ∧
      ∀ (z : Triple) (H : ℂ → ℂ) (p m : ℝ), Wide z → 1 ≤ m →
        Comparison z H p B (C*m^(-α)) (C*m^(-ξ)) (m^(-γ)) →
        |p-Phi z| ≤ K*m^(-β) := by
  let B₀ := B + (1+holderConstant)
  let D := incidence*C + holderConstant
  let b := min ξ (γ/3)
  let β := min (3*b) (α-γ)/3
  let k := 2*Real.exp 2*3*(B₀+C)^2*C
  let E := D^3+k+1
  have cp' := holderConstant_pos
  have ip := incidence_pos
  have dp : 0 < D := by unfold D;positivity
  have kp : 0 < k := by unfold k B₀;positivity
  have ep : 0 < E := by unfold E;positivity
  have bpos : 0 < b := lt_min xp (by positivity)
  have βp : 0 < β := div_pos (lt_min (by positivity) (sub_pos.mpr slack)) (by norm_num)
  have le : β ≤ b := by unfold β;linarith only [min_le_left (3*b) (α-γ)]
  refine ⟨(C+E+holderConstant)/‖τ-1‖,β,div_pos (by positivity) chord_pos,βp,?_⟩
  intro z H p m hz one a
  obtain ⟨F,f⟩ := hz.solution
  have e : m^(-γ) ∈ Ioc (0:ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos (zero_lt_one.trans_le one) _,
      Real.rpow_le_one_of_one_le_of_nonpos one (neg_nonpos.mpr gp.le)⟩
  have anchor : ‖H (inner (m^(-γ)) 0)-F (inner (m^(-γ)) 0)‖ ≤ D*m^(-b) := by
    refine (a.anchor f e).trans ?_
    unfold D
    rw [radial_power one,add_mul,← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (power_compare one (min_le_left _ _))
      (mul_pos ip cp).le) (mul_le_mul_of_nonneg_left (power_compare one (min_le_right _ _)) cp'.le)
  have cmp : ‖H (inner (m^(-γ)) (z 2))-F (inner (m^(-γ)) (z 2))‖ ≤ E*m^(-β) :=
    (three_line_power_stability tau_cube tau_ne a.regular f.regular one gp slack bpos
      (by unfold B₀;positivity : 0 ≤ B₀) cp dp.le (a.bound f) (a.by_line f)
      (inner_norm e.2 0) (inner_norm e.2 (z 2)) anchor).2
  rw [div_mul_eq_mul_div,le_div_iff₀ chord_pos]
  refine (a.output f e).trans ?_
  rw [radial_power one,add_mul,add_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (power_compare one (le.trans (min_le_left _ _))) cp.le) cmp)
    (mul_le_mul_of_nonneg_left (power_compare one (le.trans (min_le_right _ _))) cp'.le)

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC
