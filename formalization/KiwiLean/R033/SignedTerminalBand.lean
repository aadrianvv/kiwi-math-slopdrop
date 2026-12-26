import KiwiLean.R033.SignedTerminalLimit

/-! The two-sided band on which a perturbed test can disagree with
the fixed limiting test. This compares indicators on the same samples,
so arbitrary auxiliary marks can be retained. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def terminalBase (z : TerminalState) : TerminalState := ((2,0),z.2)

def terminalLower (z : TerminalState) : TerminalState := ((z.1.1,-z.1.2),z.2)

def terminalBand (K : ℝ) : Set TerminalState :=
  let A := compactTerminalEvent K
  (A ∩ terminalBase ⁻¹' (interior A)ᶜ) ∪
    (terminalBase ⁻¹' A ∩ terminalLower ⁻¹' (interior A)ᶜ)

theorem terminalBand_closed (K : ℝ) : IsClosed (terminalBand K) := by
  have b : Continuous terminalBase := continuous_const.prodMk continuous_snd
  have l : Continuous terminalLower :=
    (continuous_fst.fst.prodMk continuous_fst.snd.neg).prodMk continuous_snd
  have h := compactTerminalEvent_closed K
  exact (h.inter (isOpen_interior.isClosed_compl.preimage b)).union
    ((h.preimage b).inter (isOpen_interior.isClosed_compl.preimage l))

theorem terminalBand_limit {μ : ProbabilityMeasure ReverseHistory}
    (null : NoSignedContact (μ.map (reverseSignedAt 0))) {K : ℝ} (kp : 0 ≤ K)
    {P : ℕ → ProbabilityMeasure TerminalFour} (weak : Tendsto P atTop (𝓝 (signedFourLaw μ)))
    {j b : ℕ → ℝ} (jt : Tendsto j atTop (𝓝 2)) (bt : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => (P n : Measure TerminalFour).real
      (Prod.mk (j n,b n) ⁻¹' terminalBand K)) atTop (𝓝 0) := by
  let Q := fun n => (diracProba (j n,b n)).prod (P n)
  let U := (diracProba ((2,0) : ℝ × ℝ)).prod (signedFourLaw μ)
  have tw : Tendsto Q atTop (𝓝 U) :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp
      (((continuous_diracProba.tendsto _).comp (jt.prodMk_nhds bt)).prodMk_nhds weak)
  have closed := terminalBand_closed K
  have zero : (U : Measure TerminalState) (terminalBand K) = 0 := by
    change (Measure.dirac ((2,0) : ℝ × ℝ)).prod (signedFourLaw μ : Measure TerminalFour) _ = 0
    rw [Measure.dirac_prod,Measure.map_apply measurable_prodMk_left closed.measurableSet]
    apply measure_mono_null _ (null.terminal_frontier kp 2 0)
    intro z hz
    rcases hz with h | h
    · exact ⟨subset_closure h.1,h.2⟩
    · have E : terminalLower ((2,0),z) = ((2,0),z) := by simp [terminalLower]
      exact ⟨subset_closure h.1,fun t => h.2 (E.symm ▸ t)⟩
  have nf : (U : Measure TerminalState) (frontier (terminalBand K)) = 0 :=
    measure_mono_null closed.frontier_subset zero
  have H := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' tw nf
  rw [zero] at H
  have out := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp H
  rw [ENNReal.toReal_zero] at out
  apply out.congr
  intro n
  change (((Measure.dirac (j n,b n)).prod (P n : Measure TerminalFour)) (terminalBand K)).toReal = _
  rw [Measure.dirac_prod,Measure.map_apply measurable_prodMk_left closed.measurableSet]
  rfl

theorem terminalBand_contains {K j b : ℝ} {z : TerminalFour} {A : Prop}
    (lower : z ∈ compactTerminalTest K j (-b) → A)
    (upper : A → z ∈ compactTerminalTest K j b)
    (fail : (A ∧ z ∉ compactTerminalTest K 2 0) ∨ (z ∈ compactTerminalTest K 2 0 ∧ ¬ A)) :
    ((j,b),z) ∈ terminalBand K := by
  rcases fail with h|h
  · exact Or.inl ⟨upper h.1,fun t => h.2 (show ((2,0),z) ∈ compactTerminalEvent K from interior_subset t)⟩
  exact Or.inr ⟨h.1,fun t => h.2 (lower (show ((j,-b),z) ∈ compactTerminalEvent K from interior_subset t))⟩

#print axioms terminalBand_limit
end KiwiLean.R033
