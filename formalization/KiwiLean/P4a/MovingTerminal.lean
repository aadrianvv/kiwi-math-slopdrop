import KiwiLean.P4a.MovingJensen
import Mathlib.MeasureTheory.Function.L2Space

/-! Final vectors as elements of L². The testing functional may have
arbitrary sign but must vanish away from the negative states. -/
namespace KiwiLean.P4a.Moving
open Filter MeasureTheory Measure Set
open scoped ENNReal symmDiff RealInnerProductSpace
noncomputable section

variable {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {μ : Measure E} {Z : Ω → E} {D : Set E}
    [IsProbabilityMeasure μ]

def terminal (hz : Measurable Z) (hl : P.map Z = μ) (A : Set Ω) : Lp ℝ 2 μ :=
  (condition_memLp hz hl A).toLp _

theorem terminal_ae (hz : Measurable Z) (hl : P.map Z = μ) (A : Set Ω) :
    ⇑(terminal hz hl A) =ᵐ[μ] density P Z μ A :=
  (condition_memLp hz hl A).coeFn_toLp

theorem terminal_norm (hz : Measurable Z) (hl : P.map Z = μ) (A : Set Ω) :
    ‖terminal hz hl A‖ ≤ 1 := by
  have he : ∀ᵐ x ∂μ, ‖terminal hz hl A x‖ ≤ 1 := by
    filter_upwards [terminal_ae hz hl A,condition_le_one hz hl A] with x hx hx'
    rwa [hx,Real.norm_eq_abs,abs_of_nonneg
      (show 0 ≤ density P Z μ A x from ENNReal.toReal_nonneg)]
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound zero_le_one he

def mask (hd : MeasurableSet D) (v : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  ((Lp.memLp v).indicator hd.nullMeasurableSet).toLp _

omit [IsProbabilityMeasure μ] in
lemma mask_ae (hd : MeasurableSet D) (v : Lp ℝ 2 μ) :
    ⇑(mask hd v) =ᵐ[μ] D.indicator v :=
  ((Lp.memLp v).indicator hd.nullMeasurableSet).coeFn_toLp

omit [IsProbabilityMeasure μ] in
lemma masked_inner (hd : MeasurableSet D) {g : Lp ℝ 2 μ}
    (hg : ∀ᵐ x ∂μ, x ∉ D → g x = 0) (v : Lp ℝ 2 μ) :
    ⟪g,mask hd v⟫ = ⟪g,v⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg,mask_ae hd v] with x hx hv
  rw [hv]
  by_cases h : x ∈ D
  · rw [indicator_of_mem h]
  rw [hx h,inner_zero_left,inner_zero_left]

variable [IsFiniteMeasure P]

theorem terminal_jensen (hz : Measurable Z) (hl : P.map Z = μ)
    (hd : MeasurableSet D) (A B : Set Ω) :
    ‖mask hd (terminal hz hl A - terminal hz hl B)‖^2 ≤
      P.real (Z ⁻¹' D ∩ (A ∆ B)) := by
  have he : ⇑(terminal hz hl A - terminal hz hl B) =ᵐ[μ]
      fun x ↦ density P Z μ A x - density P Z μ B x :=
    (Lp.coeFn_sub _ _).trans ((terminal_ae hz hl A).sub (terminal_ae hz hl B))
  rw [Lp.norm_def,eLpNorm_congr_ae (mask_ae hd _),
    eLpNorm_indicator_eq_eLpNorm_restrict hd.nullMeasurableSet,eLpNorm_congr_ae (ae_restrict_of_ae he)]
  exact terminal_sq hz hl hd A B

#print axioms terminal_norm
#print axioms masked_inner
#print axioms terminal_jensen
end
end KiwiLean.P4a.Moving
