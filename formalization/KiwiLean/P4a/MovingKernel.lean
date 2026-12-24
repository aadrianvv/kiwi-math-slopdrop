import KiwiLean.P4a.MovingDensity
import KiwiLean.P4a.SuperInterpolation
import KiwiLean.P4a.KernelLinear

/-! Quantitative norm comparison for arbitrary tests on a fixed free
endpoint law. Interpolation is applied only once, to the joint measure
of disagreement, not to the two kernels separately. -/
namespace KiwiLean.P4a.Moving
open Filter MeasureTheory Measure Set
open scoped ENNReal symmDiff
noncomputable section

variable {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {μ : Measure E} [IsFiniteMeasure μ]

lemma kernel_gap {k l : E × E → ℝ} (hk : MemLp k 2 (μ.prod μ))
    (hl : MemLp l 2 (μ.prod μ)) :
    ‖kernelOp μ k - kernelOp μ l‖ ≤ (eLpNorm (k-l) 2 (μ.prod μ)).toReal := by
  rw [← kernelLift_apply hk,← kernelLift_apply hl,← map_sub,← MemLp.toLp_sub,
    kernelLift_apply (hk.sub hl)]
  exact (kernelOp_bound (hk.sub hl)).trans_eq (Lp.norm_toLp _ (hk.sub hl))

def transition (P : Measure Ω) (Z : Ω → E × E) (μ : Measure E)
    [IsFiniteMeasure μ] (A : Set Ω) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  kernelOp μ (density P Z (μ.prod μ) A)

variable [IsFiniteMeasure P]

theorem transition_bound {ν : Measure (E × E)} [IsFiniteMeasure ν]
    (hs : SuperDensity (μ.prod μ) ν) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ (Z : Ω → E × E), Measurable Z → P.map Z = ν →
      ∀ A B : Set Ω, ‖transition P Z μ A - transition P Z μ B‖ ≤
        C * (P.real (A ∆ B))^δ := by
  obtain ⟨C,δ,hC,hδ,h⟩ := hs.interpolation
  refine ⟨C,δ,hC,hδ,?_⟩
  intro Z hz he A B
  have ht (U : Set Ω) : traceLaw P Z U ≤ ν := (traceLaw_le hz).trans_eq he
  have hi (U : Set Ω) : MemLp (density P Z (μ.prod μ) U) 2 (μ.prod μ) :=
    hs.toL2.dominated (ht U)
  have hc : P.map Z ≪ μ.prod μ := he ▸ hs.toL2.equivalent.1
  have hmass : (traceLaw P Z (A ∆ B)).real univ = P.real (A ∆ B) := by
    simp only [Measure.real,traceLaw_apply hz MeasurableSet.univ,preimage_univ,univ_inter]
  refine (kernel_gap (hi A) (hi B)).trans ?_
  rw [← hmass]
  refine le_trans ?_ (h _ (ht (A ∆ B)))
  refine ENNReal.toReal_mono (hi (A ∆ B)).eLpNorm_ne_top ?_
  refine eLpNorm_mono_ae_real ((hi A).sub (hi B)).aestronglyMeasurable ?_
  simpa only [Real.norm_eq_abs,Pi.sub_apply,density] using density_gap hz hc A B

#print axioms kernel_gap
#print axioms transition_bound
end
end KiwiLean.P4a.Moving
