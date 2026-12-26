import KiwiLean.S0003.NewtonExpansion

/-! Arithmetic of the first-order energy error. The deficit
allocated to a test is uniform in the starting measure. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped RealInnerProductSpace
namespace Newton
open Arrangement
open scoped ENNReal

lemma energy_budget {δ τ p M ε m : ℝ} (dp : 0 < δ) (tp : 0 < τ) (pp : 0 < p)
    (mp : 0 < M) (ep : 0 < ε) (et : ε*(1+p) ≤ τ/2)
    {E F W : ℝ≥0∞}
    (N : E ≤ ENNReal.ofReal (1 + τ/(2*(p*M+ε))))
    (B : ENNReal.ofReal (M+m-ε) ≤ W)
    (H : F + ENNReal.ofReal (δ*p) * W ≤ ENNReal.ofReal (1 + δ*(p*M+ε)) * E) :
    F ≤ ENNReal.ofReal (E.toReal + δ*(τ-p*m)) := by
  have en := ne_top_of_le_ne_top ENNReal.ofReal_ne_top N
  have P := (add_le_add (le_refl F) (mul_le_mul_right B _)).trans H
  have Z := ENNReal.mul_ne_top ENNReal.ofReal_ne_top en (a := ENNReal.ofReal (1+δ*(p*M+ε)))
  have f := ne_top_of_le_ne_top Z ((le_add_right le_rfl).trans P)
  have L := ENNReal.toReal_mono Z P
  rw [ENNReal.toReal_add f (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ δ*p),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 + δ*(p*M+ε))] at L
  have A := ENNReal.toReal_mono ENNReal.ofReal_ne_top N
  rw [ENNReal.toReal_ofReal (by positivity)] at A
  have K : (p*M+ε)*E.toReal ≤ p*M+ε + τ/2 := by
    refine (mul_le_mul_of_nonneg_left A (by positivity : 0 ≤ p*M+ε)).trans (le_of_eq ?_)
    field_simp
  have D := mul_le_mul_of_nonneg_left (show M+m-ε ≤ (ENNReal.ofReal (M+m-ε)).toReal from le_max_left _ _)
    (mul_pos dp pp).le
  rw [← ENNReal.ofReal_toReal f]
  apply ENNReal.ofReal_le_ofReal
  linarith [mul_le_mul_of_nonneg_left K dp.le,mul_le_mul_of_nonneg_left et dp.le]

lemma reciprocal_upper (a : ℝ) {τ η : ℝ} (tp : 0 < τ) (ep : 0 < η) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < 1+δ*(a+τ) ∧
      (1+δ*(a+τ))⁻¹ ≤ 1-δ*(a+τ/2) ∧ 1-δ*(a+τ/2) ≤ 1+η := by
  have I : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have P : Tendsto (fun t => 1+t*(a+τ)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (I.mul_const (a+τ)).const_add 1
  have H : Tendsto (fun t => t*((a+τ)*(a+τ/2))) (𝓝[>] 0) (𝓝 0) := by
    simpa using I.mul_const ((a+τ)*(a+τ/2))
  have J : Tendsto (fun t => 1-t*(a+τ/2)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (I.mul_const (a+τ/2)).const_sub 1
  filter_upwards [self_mem_nhdsWithin,P.eventually (lt_mem_nhds zero_lt_one),
    H.eventually (gt_mem_nhds (half_pos tp)),J.eventually (gt_mem_nhds (lt_add_of_pos_right _ ep))]
    with δ dp p h j
  refine ⟨p,?_,le_of_lt j⟩
  rw [← one_div,div_le_iff₀ p]
  linarith [mul_le_mul_of_nonneg_left (le_of_lt h) (le_of_lt dp)]

end Newton
end KiwiLean.S0003
