import KiwiLean.R403FilteredFlow

/-!
# R403 Part II §3: strong convergence of positive filters

A single Borel cut and its scalar mass formula suffice. In particular,
this argument applies before assembling a joint PVM on section space.
Endpoint atoms are controlled by honest pointwise convergence of symbols.
-/
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate
noncomputable section
namespace KiwiLean.R403.Cotlar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : ℝ → H →L[ℂ] H} {A : Set ℝ} {Q : H →L[ℂ] H}

/-- Scalar moments together with the mass of one spectral cut. -/
def Cut (U : ℝ → H →L[ℂ] H) (Q : H →L[ℂ] H) (A : Set ℝ) : Prop :=
  ∀ x, ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (μ A).toReal = ‖Q x‖ ^ 2 ∧
    ∀ t, charFun μ t = ⟪x,U t x⟫

namespace Flow
variable (h : Flow U)
    {k : ℝ → ℂ} {w : ℝ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {x : H}

include h

theorem smooth_inner (hk : Window k w) (hm : ∀ t, charFun μ t = ⟪x,U t x⟫) :
    ⟪x,smooth U k x⟫ = ↑(∫ y, w y ∂μ) := by
  have he := h.smooth_char hk hm 0
  rw [h.zero, one_apply_eq_self, charFun_apply_real, hk.integrate] at he
  simpa only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, integral_complex_ofReal] using he

theorem smooth_square (hk : Window k w) (hm : ∀ t, charFun μ t = ⟪x,U t x⟫) :
    ‖smooth U k x‖ ^ 2 = ∫ y, w y ^ 2 ∂μ := by
  have : IsFiniteMeasure (weight μ w) := hk.finite μ
  have hc (t : ℝ) : ⟪smooth U k x,U t x⟫ = charFun (weight μ w) t := by
    rw [← h.adj, ← inner_conj_symm, h.smooth_char hk hm, charFun_neg, starRingEnd_self_apply]
  have he : ⟪smooth U k x,smooth U k x⟫ = ∫ t, k t * charFun (weight μ w) (0+t) := by
    conv_lhs => rhs; unfold smooth
    rw [← integral_inner (h.integrable hk.kernel x)]
    simp only [inner_smul_right, hc, zero_add]
  rw [hk.filtered_char, charFun_apply_real, hk.integrate, hk.integrate, inner_self_eq_norm_sq_to_K] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, ← sq, ← Complex.ofReal_pow, integral_complex_ofReal] at he
  exact he

variable {K : ℕ → ℝ → ℂ} {W : ℕ → ℝ → ℝ}

theorem diagonal_limit (hk : ∀ n, Window (K n) (W n)) (ha : MeasurableSet A)
    (hl : ∀ y, Tendsto (fun n ↦ W n y) atTop (𝓝 (A.indicator 1 y)))
    (hm : Cut U Q A) (u : H) :
    Tendsto (fun n ↦ RCLike.re ⟪u,smooth U (K n) u⟫) atTop (𝓝 (‖Q u‖ ^ 2)) ∧
    Tendsto (fun n ↦ ‖smooth U (K n) u‖ ^ 2) atTop (𝓝 (‖Q u‖ ^ 2)) := by
  obtain ⟨ν,hν,hq,hc⟩ := hm u
  have he : (∫ y, A.indicator 1 y ∂ν) = ‖Q u‖ ^ 2 := (integral_indicator_one ha).trans hq
  rw [← he]
  simp only [h.smooth_inner (hk _) hc, RCLike.re_to_complex, Complex.ofReal_re, h.smooth_square (hk _) hc]
  constructor
  · apply tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun n ↦ (hk n).meas.aestronglyMeasurable) (integrable_const 1) _ (Eventually.of_forall hl)
    exact fun n ↦ Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg ((hk n).nonneg y)]
      exact (hk n).le_one y
  · apply tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun n ↦ ((hk n).meas.pow_const 2).aestronglyMeasurable) (integrable_const 1)
    · exact fun n ↦ Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ ((hk n).nonneg y) ((hk n).le_one y)
    · exact Eventually.of_forall fun y ↦ by
        have hsq := (hl y).pow 2
        by_cases hy : y ∈ A <;> simpa [hy] using hsq

theorem strong_limit (hk : ∀ n, Window (K n) (W n)) (ha : MeasurableSet A)
    (hl : ∀ y, Tendsto (fun n ↦ W n y) atTop (𝓝 (A.indicator 1 y)))
    (hm : Cut U Q A) (hq : IsIdempotentElem Q) (u : H) :
    Tendsto (fun n ↦ smooth U (K n) u) atTop (𝓝 (Q u)) := by
  have hp : Q (Q u) = Q u := by rw [← mul_apply_eq_comp, hq.eq]
  have hz : Q (u-Q u) = 0 := by rw [map_sub, hp, sub_self]
  have h₀ : Tendsto (fun n ↦ smooth U (K n) (u-Q u)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [hz, norm_zero, Real.sqrt_sq (norm_nonneg _), zero_pow (by decide : 2 ≠ 0),
      Real.sqrt_zero, sub_zero] using (h.diagonal_limit hk ha hl hm (u-Q u)).2.sqrt
  obtain ⟨ha',hb⟩ := h.diagonal_limit hk ha hl hm (Q u)
  rw [hp] at ha' hb
  have h₁ : Tendsto (fun n ↦ smooth U (K n) (Q u)) atTop (𝓝 (Q u)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hh : Tendsto (fun n ↦ ‖smooth U (K n) (Q u)-Q u‖ ^ 2) atTop (𝓝 0) := by
      simp only [norm_sub_sq (𝕜 := ℂ), inner_re_symm _ (Q u)]
      have ht := (hb.sub (ha'.const_mul 2)).add_const (‖Q u‖ ^ 2)
      rwa [show ‖Q u‖ ^ 2 - 2 * ‖Q u‖ ^ 2 + ‖Q u‖ ^ 2 = 0 by ring] at ht
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hh.sqrt
  simpa only [← h.smooth_add (hk _).kernel, sub_add_cancel, zero_add] using h₀.add h₁

#print axioms smooth_square
#print axioms strong_limit
end Flow
end KiwiLean.R403.Cotlar
