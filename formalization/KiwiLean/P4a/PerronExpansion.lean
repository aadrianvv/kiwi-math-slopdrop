import KiwiLean.P4a.PerronProjection

/-! The leading constant of a positive sandwich is strictly positive.
Neither a spectral decomposition nor a rate is an input. -/
namespace KiwiLean.P4a.Perron
open MeasureTheory Set Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section

variable {S : Type} [MeasurableSpace S] {μ : Measure S}
    {T : ℝ → Op μ} {x y : V μ}

theorem Flow.expansion (h : Flow T)
    (hx : ∀ᵐ w ∂μ, 0 ≤ x w) (hx' : x ≠ 0)
    (hy : ∀ᵐ w ∂μ, 0 ≤ y w) (hy' : y ≠ 0) :
    ∃ θ C δ K : ℝ, 0 ≤ θ ∧ 0 < C ∧ 0 < δ ∧ 0 < K ∧
      ∀ s : ℝ, 0 < s → |exp (θ*s) * ⟪x,T s y⟫ - C| ≤ K * exp (-δ*s) := by
  obtain ⟨θ,δ,B,f,g,hθ,hδ,hB,hf,hg,hc,he⟩ := h.projection
  have hp : 0 < coeff f g y :=
    div_pos (pair_pos hg ((Lp.coeFn_nonneg _).mp hy) hy') hc
  have hq : 0 < ⟪x,f⟫ := by
    rw [real_inner_comm]
    exact pair_pos hf ((Lp.coeFn_nonneg _).mp hx) hx'
  refine ⟨θ,coeff f g y * ⟪x,f⟫,δ,‖x‖ * (B * ‖y‖),hθ,
    mul_pos hp hq,hδ,mul_pos (norm_pos_iff.mpr hx') (mul_pos hB (norm_pos_iff.mpr hy')),?_⟩
  intro s hs
  rw [← real_inner_smul_right,← real_inner_smul_right,← inner_sub_right,mul_assoc]
  exact (abs_real_inner_le_norm x _).trans
    (mul_le_mul_of_nonneg_left (he s hs y) (norm_nonneg _))

#print axioms Flow.expansion
end
end KiwiLean.P4a.Perron
