import KiwiLean.R404.ReservoirCoupling

/-! FISHER §3 (5)–(6): conditioning costs the inverse conditioning
probability in density; a first-moment estimate on the mass *difference*
sets the upper cutoff. No bound on the mean mass of a rough wired
boundary is needed. The geometric coupling and arm estimates remain
inputs. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal Real ProbabilityTheory

namespace KiwiLean.R404

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]

/-- Every measurable image of a conditional law is dominated by the
image of the original law times the inverse conditioning probability. -/
theorem conditional_pushforward_density {μ : Measure Ω} {T : Set Ω}
    {f : Ω → Γ} (hf : Measurable f) :
    Measure.map f μ[|T] ≤ (μ T)⁻¹ • Measure.map f μ := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.map_apply hf hs, ProbabilityTheory.cond, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul, Measure.restrict_apply (hf hs), Measure.map_apply hf hs]
  exact mul_le_mul_right (show μ ((f ⁻¹' s) ∩ T) ≤ μ (f ⁻¹' s) from measure_mono inter_subset_left) _

/-- If the conditioning probability is uniformly positive, density
domination remains uniform under taking a mass statistic. -/
theorem conditional_pushforward_density_of_real_lower {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Set Ω} {f : Ω → Γ} (hf : Measurable f) {c : ℝ} (hc : 0 < c)
    (hT : c ≤ μ.real T) :
    Measure.map f μ[|T] ≤ ENNReal.ofReal (1/c) • Measure.map f μ := by
  refine (conditional_pushforward_density hf).trans ?_
  have h : ENNReal.ofReal c ≤ μ T := by
    conv_rhs => rw [← ENNReal.ofReal_toReal (measure_ne_top μ T)]
    exact ENNReal.ofReal_le_ofReal hT
  have he : (μ T)⁻¹ ≤ ENNReal.ofReal (1/c) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos hc, ENNReal.inv_le_inv]
    exact h
  refine Measure.le_iff.mpr fun s hs => ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [mul_comm ((μ T)⁻¹), mul_comm (ENNReal.ofReal (1 / c))]
  exact mul_le_mul_right he _

/-- Markov supplies a two-sided window for the mass difference from its
one-sided event and first-moment bound. M is t^d in FISHER (5)–(6). -/
theorem bounded_difference_window_of_mean {μ : Measure Ω} [IsFiniteMeasure μ]
    {D : Ω → ℝ} {M C b δ : ℝ} (hM : 0 < M) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hD : 0 ≤ᵐ[μ] D) (hI : Integrable D μ) (mean : (∫ ω, D ω ∂μ) ≤ C*M)
    (large : δ ≤ μ.real {ω | b*M ≤ D ω}) :
    δ/2 ≤ μ.real {ω | b*M ≤ D ω ∧ D ω ≤ (2*(C+1)/δ)*M} := by
  let U := (2 * (C+1) / δ) * M
  have hU : 0 < U := by unfold U; positivity
  have hbad : μ.real {ω | U < D ω} ≤ δ/2 := by
    have h := (mul_meas_ge_le_integral_of_nonneg hD hI U).trans mean
    have le' : μ.real {ω | U < D ω} ≤ μ.real {ω | U ≤ D ω} :=
      measureReal_mono (fun ω hw => show U ≤ D ω from le_of_lt (show U < D ω from hw))
    apply (mul_le_mul_iff_right₀ hU).mp
    refine (mul_le_mul_of_nonneg_left le' hU.le).trans ?_
    have he : U * (δ/2) = (C+1)*M := by
      unfold U
      field_simp
    rw [he]
    exact h.trans (by nlinarith)
  have hsub : {ω | b*M ≤ D ω} ⊆ {ω | b*M ≤ D ω ∧ D ω ≤ U} ∪ {ω | U < D ω} := by
    intro ω hw
    exact if h : D ω ≤ U then Or.inl ⟨hw,h⟩ else Or.inr (lt_of_not_ge h)
  have h := large.trans ((measureReal_mono hsub).trans (measureReal_union_le _ _))
  change δ/2 ≤ μ.real {ω | b*M ≤ D ω ∧ D ω ≤ U}
  linarith

/-- Core analytic implication from FISHER (6), a one-sided success
probability, and domination of the second marginal. The upper window in
the conclusion is obtained by Markov, not added as a new assumption. -/
theorem phaseCouplingCertificate_of_mean_and_lower {ν : Measure ℕ} {γ : Measure (ℕ × ℕ)}
    [IsProbabilityMeasure γ] {θ b Cδ δ lo C M : ℝ}
    (hfirst : Measure.map Prod.fst γ = ν) (hsecond : Measure.map Prod.snd γ ≤ ENNReal.ofReal Cδ • ν)
    (hM : 0 < M) (hC : 0 ≤ C) (hδ : 0 < δ) (hlo : 0 ≤ lo)
    (hθlo : b ≤ |θ| * (lo*M)) (hθhi : |θ| * ((2*(C+1)/δ)*M) ≤ π)
    (monotone : ∀ᵐ u ∂γ, (u.2 : ℝ) ≤ (u.1 : ℝ))
    (hI : Integrable (fun u : ℕ × ℕ => (u.1 : ℝ) - (u.2 : ℝ)) γ)
    (mean : (∫ u : ℕ × ℕ, (u.1 : ℝ) - (u.2 : ℝ) ∂γ) ≤ C*M)
    (large : δ ≤ γ.real {u : ℕ × ℕ | lo*M ≤ (u.1 : ℝ) - (u.2 : ℝ)}) :
    PhaseCouplingCertificate ν θ b Cδ (δ/2) :=
  phaseCouplingCertificate_of_size_window hfirst hsecond (mul_nonneg hlo hM.le) hθlo hθhi
    (bounded_difference_window_of_mean hM hC hδ
      (monotone.mono fun _ h => sub_nonneg.mpr h) hI mean large)

#print axioms conditional_pushforward_density_of_real_lower
#print axioms bounded_difference_window_of_mean
#print axioms phaseCouplingCertificate_of_mean_and_lower

end KiwiLean.R404
