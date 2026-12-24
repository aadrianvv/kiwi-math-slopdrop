import KiwiLean.P4a.MovingReadback
import KiwiLean.P4a.MovingTraces

/-! Plug-in laws for any measurable or completed event on the individual
blocks. The rank-one estimate and the product formula use the very same
terminal vector and full-reference transition operator. -/
namespace KiwiLean.P4a.Moving
open Filter MeasureTheory ProbabilityTheory Measure Set
open scoped ENNReal
noncomputable section

variable {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {μ : Measure E} [IsProbabilityMeasure μ]
    {F : Ω → E} {Z : ℝ → Ω → E}

lemma terminal_nonneg (hf : Measurable F) (hl : P.map F = μ) (A : Set Ω) :
    0 ≤ terminal hf hl A := by
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [terminal_ae hf hl A] with x hx
  rw [hx]
  exact ENNReal.toReal_nonneg

variable [IsFiniteMeasure P]

theorem terminal_law (hf : Measurable F) (hl : P.map F = μ) (A : Set Ω) :
    (P.restrict A).map F = μ.withDensity (liftPos (terminal hf hl A)) := by
  have hc : P.map F ≪ μ := by rw [hl]
  refine (traceLaw_eq (A := A) hf hc).trans (withDensity_congr_ae ?_)
  filter_upwards [terminal_ae hf hl A] with x hx
  rw [liftPos,hx]

theorem trace_action {F : Ω → E × E} (hf : Measurable F)
    (hfree : EquivalentL2 (μ.prod μ) (P.map F)) (A : Set Ω) :
    KernelAction μ (density P F (μ.prod μ) A) (transition P F μ A) ∧
      (P.restrict A).map F = (μ.prod μ).withDensity
        (fun p ↦ ENNReal.ofReal (density P F (μ.prod μ) A p)) := by
  have hi : MemLp (density P F (μ.prod μ) A) 2 (μ.prod μ) :=
    hfree.dominated (traceLaw_le hf)
  refine ⟨⟨density_meas,Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg,?_⟩,
    traceLaw_eq hf hfree.equivalent.1⟩
  intro v
  exact (kernelOp_integrable hi v).and (kernelOp_apply hi v)

theorem unit_action (hs : StationaryState Z P) (hz : ∀ t, Measurable (Z t))
    (hfree : SuperDensity (μ.prod μ) (P.map (pair Z 0 1))) (m : ℝ) (A : Set Ω) :
    KernelAction μ (density P (pair Z m 1) (μ.prod μ) A)
      (transition P (pair Z m 1) μ A) ∧
      (P.restrict A).map (fun ω ↦ (Z m ω,Z (m+1) ω)) = (μ.prod μ).withDensity
        (fun p ↦ ENNReal.ofReal (density P (pair Z m 1) (μ.prod μ) A p)) := by
  apply trace_action (pair_meas hz m 1) _ A
  rw [stationary_pair hs]
  exact hfree.toL2

#print axioms terminal_nonneg
#print axioms terminal_law
#print axioms unit_action
end
end KiwiLean.P4a.Moving
