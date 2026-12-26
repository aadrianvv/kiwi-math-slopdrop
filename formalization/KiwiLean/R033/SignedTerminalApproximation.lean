import KiwiLean.R033.SignedTerminalBand

/-! A vanishing conditional mean error suffices for convergence in
probability of the actual test to the fixed terminal indicator, without
assuming independence of the approximation error and the readout. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {X : Type} [MeasurableSpace X]

theorem conditional_error_threshold {V : Measure X} [IsFiniteMeasure V] {A : ℕ → Set X}
    (ma : ∀ n, MeasurableSet (A n)) {E : ℕ → X → ℝ}
    (int : ∀ n, Integrable (E n) V) (pos : ∀ n, 0 ≤ᵐ[V] E n)
    (small : Tendsto (fun n => (∫ z in A n, E n z ∂V)/V.real (A n)) atTop (𝓝 0)) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ Tendsto
      (fun n => (ProbabilityTheory.cond V (A n)).real {z | b n ≤ E n z}) atTop (𝓝 0) := by
  let c := fun n => (∫ z in A n, E n z ∂V)/V.real (A n)
  let b := fun n => sqrt (c n) + 1/((n:ℝ)+1)
  have ep (n) : 0 ≤ c n := div_nonneg
    (integral_nonneg_of_ae (ae_restrict_of_ae (pos n))) measureReal_nonneg
  have bt : Tendsto b atTop (𝓝 0) := by
    simpa only [sqrt_zero,zero_add] using small.sqrt.add tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨b,bt,squeeze_zero (fun _ => measureReal_nonneg) ?_ bt⟩
  intro n
  have bp : 0 < b n := by unfold b; positivity
  have b2 : c n ≤ b n * b n := by
    have le : sqrt (c n) ≤ b n := le_add_of_nonneg_right (by positivity)
    exact (mul_self_sqrt (ep n)).symm.le.trans (mul_self_le_mul_self (sqrt_nonneg _) le)
  have cost := mul_meas_ge_le_integral_of_nonneg (μ := V.restrict (A n)) (f := E n)
    (ae_restrict_of_ae (pos n)) (int n).integrableOn (b n)
  rw [measureReal_restrict_apply' (ma n),inter_comm] at cost
  apply le_of_mul_le_mul_left _ bp
  rw [measureReal_def,cond_apply (ma n),ENNReal.toReal_mul,ENNReal.toReal_inv]
  refine le_trans ?_ ((div_le_div_of_nonneg_right cost measureReal_nonneg).trans b2)
  simp only [measureReal_def]
  exact le_of_eq (by ring)

theorem compactTerminal_approximation {μ : ProbabilityMeasure ReverseHistory}
    (null : NoSignedContact (μ.map (reverseSignedAt 0))) {K : ℝ} (kp : 0 ≤ K)
    {P : ℕ → ProbabilityMeasure TerminalFour} (weak : Tendsto P atTop (𝓝 (signedFourLaw μ)))
    {W : ℕ → Measure X} {Y : ℕ → X → TerminalFour}
    (push : ∀ n, MeasurePreserving (Y n) (W n) (P n : Measure TerminalFour))
    {j : ℕ → ℝ} (jt : Tendsto j atTop (𝓝 2)) {E : ℕ → X → ℝ}
    (tail : ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧
      Tendsto (fun n => (W n).real {z | b n ≤ E n z}) atTop (𝓝 0))
    {T : ℕ → Set X}
    (test : ∀ n, ∀ᵐ z ∂W n, ∀ b : ℝ, E n z < b →
      (Y n z ∈ compactTerminalTest K (j n) (-b) → z ∈ T n) ∧
      (z ∈ T n → Y n z ∈ compactTerminalTest K (j n) b)) :
    Tendsto (fun n => (W n).real (T n ∆ (Y n ⁻¹' compactTerminalTest K 2 0))) atTop (𝓝 0) := by
  obtain ⟨b,bt,small⟩ := tail
  have lim := (terminalBand_limit null kp weak jt bt).add small
  rw [zero_add] at lim
  refine squeeze_zero (fun n => measureReal_nonneg) ?_ lim
  intro n
  let _ : IsProbabilityMeasure (W n) := (Measure.isProbabilityMeasure_map_iff
    (push n).measurable.aemeasurable).mp (by rw [(push n).map_eq]; infer_instance)
  let B := Prod.mk (j n,b n) ⁻¹' terminalBand K
  have m : MeasurableSet B := (terminalBand_closed K).measurableSet.preimage measurable_prodMk_left
  have le : T n ∆ (Y n ⁻¹' compactTerminalTest K 2 0) ≤ᵐ[W n]
      Y n ⁻¹' B ∪ {z | b n ≤ E n z} := by
    filter_upwards [test n] with z h hz
    rcases le_or_gt (b n) (E n z) with big|tiny
    · exact Or.inr big
    exact Or.inl (terminalBand_contains (h _ tiny).1 (h _ tiny).2 hz)
  have cost := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae le)
  have eq : (W n).real (Y n ⁻¹' B) = (P n : Measure TerminalFour).real B :=
    congrArg ENNReal.toReal ((push n).measure_preimage m.nullMeasurableSet)
  exact cost.trans ((measureReal_union_le ..).trans_eq (congrArg (· + _) eq))

#print axioms compactTerminal_approximation
end KiwiLean.R033
