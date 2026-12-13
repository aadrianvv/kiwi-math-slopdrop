import KiwiLean.P4a.MovingRepresentation
import KiwiLean.P4a.WindowGrid
import KiwiLean.P4a.KernelAction

/-! Marginalization of the surviving two-endpoint law and the terminal
vector for every duration, including zero and an empty test set. -/
namespace KiwiLean.P4a.Moving
open Filter MeasureTheory ProbabilityTheory Measure Set
open scoped ENNReal
noncomputable section

variable {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {μ : Measure E} {D : Set E}
    [IsProbabilityMeasure μ] {F G : Ω → E} {A : Set Ω}

lemma terminal_on_set (hf : Measurable F) (hl : P.map F = μ) (hd : MeasurableSet D)
    (he : A =ᵐ[P] F ⁻¹' D) :
    terminal hf hl A = project hd (terminalOne μ) := by
  have ht : traceLaw P F A = μ.restrict D := by
    rw [traceLaw,Measure.restrict_congr_set he,← Measure.restrict_map hf hd,hl]
  rw [project_apply]
  apply Lp.ext
  filter_upwards [terminal_ae hf hl A,mask_ae hd (terminalOne μ),terminalOne_ae μ,
    rnDeriv_restrict_self μ hd] with x hx hy ho hd'
  rw [hx,hy,density,ht,hd']
  by_cases h : x ∈ D
  · rw [indicator_of_mem h,indicator_of_mem h,ho,Pi.one_apply,ENNReal.toReal_one]
  rw [indicator_of_notMem h,indicator_of_notMem h,ENNReal.toReal_zero]

theorem terminal_zero {Z : ℝ → Ω → E} {g : E → ℝ}
    (hz : Measurable (Z 0)) (hl : P.map (Z 0) = μ) (hg : Measurable g)
    (hn : ∀ᵐ ω ∂P, g (Z 0 ω) ≠ 0) :
    terminal hz hl (window Z g (grid 0) 0) =
      project (measurableSet_lt hg (measurable_const (a := (0:ℝ)))) (terminalOne μ) := by
  refine terminal_on_set hz hl _ ?_
  filter_upwards [hn] with ω hw
  have he (i : ℚ) : grid 0 i = 0 := le_antisymm (grid_mem le_rfl i).2 (grid_mem le_rfl i).1
  simp only [window,mem_ofPred_eq,mem_preimage,he,add_zero,forall_const]
  exact propext ⟨fun h ↦ lt_of_le_of_ne h hw, fun h ↦ h.le⟩

variable [IsFiniteMeasure P]

lemma terminal_lintegral (hf : Measurable F) (hl : P.map F = μ) (A : Set Ω)
    {u : E → ℝ≥0∞} (hu : Measurable u) :
    (∫⁻ ω in A, u (F ω) ∂P) =
      ∫⁻ x, u x * ENNReal.ofReal (terminal hf hl A x) ∂μ := by
  have hc : P.map F ≪ μ := by rw [hl]
  have ht := traceLaw_eq (A := A) hf hc
  rw [traceLaw] at ht
  rw [← lintegral_map hu hf,ht,
    lintegral_withDensity_eq_lintegral_mul _ density_meas.ennreal_ofReal hu]
  apply lintegral_congr_ae
  filter_upwards [terminal_ae hf hl A] with x hx
  rw [hx,Pi.mul_apply,mul_comm]

lemma terminal_price (hf : Measurable F) (hl : P.map F = μ) (hG : Measurable G)
    {K : E × E → ℝ} (hm : Measurable K)
    (hp : traceLaw P (fun ω ↦ (F ω,G ω)) A =
      (μ.prod μ).withDensity (fun x ↦ ENNReal.ofReal (K x))) :
    liftPos (terminal hf hl A) =ᵐ[μ] price μ K (fun _ ↦ 1) := by
  apply equal_price (liftPos_meas _) (price_meas hm measurable_const)
  intro u hu
  have he := price_pair (P := P.restrict A) hf hG hm hp hu
    (measurable_const (a := (1:ℝ≥0∞)))
  simp only [mul_one] at he
  exact (terminal_lintegral hf hl A hu).symm.trans he

theorem terminal_kernel (hf : Measurable F) (hl : P.map F = μ) (hG : Measurable G)
    {K : E × E → ℝ} (hm : Measurable K) (hk : MemLp K 2 (μ.prod μ))
    (hn : ∀ᵐ x ∂μ.prod μ, 0 ≤ K x)
    (hp : traceLaw P (fun ω ↦ (F ω,G ω)) A =
      (μ.prod μ).withDensity (fun x ↦ ENNReal.ofReal (K x))) :
    terminal hf hl A = kernelOp μ K (terminalOne μ) := by
  apply Lp.ext
  filter_upwards [terminal_price hf hl hG hm hp,terminal_ae hf hl A,
    price_one_ae hk hn (kernelOp_apply hk (terminalOne μ))] with x he hf' hk'
  have ha : 0 ≤ terminal hf hl A x := by rw [hf']; exact ENNReal.toReal_nonneg
  exact (ENNReal.ofReal_eq_ofReal_iff ha hk'.1).mp (he.trans hk'.2)

theorem terminal_transition (hf : Measurable F) (hl : P.map F = μ) (hG : Measurable G)
    (hfree : EquivalentL2 (μ.prod μ) (P.map fun ω ↦ (F ω,G ω))) (A : Set Ω) :
    terminal hf hl A = transition P (fun ω ↦ (F ω,G ω)) μ A (terminalOne μ) :=
  terminal_kernel hf hl hG density_meas
    (hfree.dominated (traceLaw_le (hf.prodMk hG))) (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    (traceLaw_eq (hf.prodMk hG) hfree.equivalent.1)

#print axioms terminal_zero
#print axioms terminal_lintegral
#print axioms terminal_price
#print axioms terminal_transition
end
end KiwiLean.P4a.Moving
