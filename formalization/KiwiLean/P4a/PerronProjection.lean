import KiwiLean.P4a.PerronDecay

/-! Uniform real-time rank-one expansion, in operator norm. -/
namespace KiwiLean.P4a.Perron
open MeasureTheory Set Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section

variable {S : Type} [MeasurableSpace S] {μ : Measure S}
    {T : ℝ → Op μ} {A : Op μ} {g f : V μ} {q d : ℝ}

theorem Principal.project_bound (e : Principal A q f g) (hd : 0 < d) (x : V μ) :
    gauge g d (x - coeff f g x • f) ≤
      (d + ‖g‖) * (1 + ‖g‖ / ⟪g,f⟫ * ‖f‖) * ‖x‖ := by
  have hc := e.cross
  have h₁ : |coeff f g x| ≤ ‖g‖ / ⟪g,f⟫ * ‖x‖ := by
    rw [coeff,abs_div,abs_of_pos hc,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) hc.le
  let y := x - coeff f g x • f
  have h₂ : ‖y‖ ≤ (1 + ‖g‖ / ⟪g,f⟫ * ‖f‖) * ‖x‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,add_mul,one_mul,mul_right_comm (_ / _) ‖f‖]
    exact add_le_add_right (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)) _
  have h₃ : mass g y ≤ ‖g‖ * ‖y‖ := by
    refine (le_abs_self ⟪g,|y|⟫).trans ((abs_real_inner_le_norm _ _).trans_eq ?_)
    rw [norm_abs_eq_norm]
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (by positivity))
  rw [add_mul]
  exact max_le (le_add_of_nonneg_right (by positivity))
    (h₃.trans (le_add_of_nonneg_left (by positivity)))

theorem Flow.projection (h : Flow T) :
    ∃ (θ δ K : ℝ) (f g : V μ), 0 ≤ θ ∧ 0 < δ ∧ 0 < K ∧
      (∀ᵐ w ∂μ, 0 < f w) ∧ (∀ᵐ w ∂μ, 0 < g w) ∧ 0 < ⟪g,f⟫ ∧
      ∀ s : ℝ, 0 < s → ∀ x : V μ,
        ‖exp (θ*s) • T s x - coeff f g x • f‖ ≤ K * ‖x‖ * exp (-δ*s) := by
  obtain ⟨q,f,g,e⟩ := h.principal
  obtain ⟨θ,hθ,hm⟩ := h.normalize e
  obtain ⟨d,δ,hd,hδ,hr⟩ := h.decay e hθ hm
  have hc := e.cross
  let C := exp ((θ+δ)*2) / d
  let B := (d + ‖g‖) * (1 + ‖g‖ / ⟪g,f⟫ * ‖f‖)
  have hc' : 0 < C := by unfold C; positivity
  have hb : 0 < B := by unfold B; positivity
  refine ⟨θ,δ,C*B,f,g,hθ,hδ,mul_pos hc' hb,e.f_pos,e.g_pos,hc,?_⟩
  intro s hs x
  let y := x - coeff f g x • f
  have hy : exp (θ*s) • T s x - coeff f g x • f = exp (θ*s) • T s y := by
    unfold y
    rw [map_sub,map_smul,smul_sub,smul_comm (exp (θ*s)) (coeff f g x),hm _ hs]
  rw [hy,norm_smul,Real.norm_of_nonneg (exp_pos _).le,neg_mul,exp_neg,← div_eq_mul_inv,
    le_div_iff₀ (exp_pos _)]
  rw [mul_right_comm _ ‖T s y‖,← exp_add,← add_mul,mul_assoc]
  exact (hr s hs y (e.center x)).trans
    (mul_le_mul_of_nonneg_left (e.project_bound hd x) hc'.le)

#print axioms Flow.projection
end
end KiwiLean.P4a.Perron
