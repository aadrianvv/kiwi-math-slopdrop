import KiwiLean.P5e.DurationTail
import KiwiLean.P5e.RestartIID

/-! Marginal laws and a uniform cubic clock bound for the actual
sequence of stopped continuous paths. -/
namespace KiwiLean.P5e.Bonus
open MeasureTheory ProbabilityTheory KiwiLean.P5d Restart Finset
open scoped NNReal ENNReal
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℕ → VectorD 2} {B : ProbabilityMeasure Piece}
  {τ : Restart.Path → ℝ≥0∞} {C η : ℝ}

def elapsed (τ : Restart.Path → ℝ≥0∞) (i : ℕ) (x : Restart.Path) : ℝ :=
  (parts τ i x).1

theorem elapsed_zero (τ : Restart.Path → ℝ≥0∞) (x : Restart.Path) :
    elapsed τ 0 x = (τ x).toReal := rfl

theorem elapsed_meas (ht : Stop τ) (i : ℕ) : Measurable (elapsed τ i) :=
  measurable_coe_nnreal_real.comp (parts_meas ht i).fst

theorem elapsed_law (hB : BrownianMesh X μ B) (ht : Stop τ)
    (hf : ∀ᵐ x ∂Law B, τ x ≠ ∞) (i : ℕ) :
    IdentDistrib (elapsed τ 0) (elapsed τ i) (Law B) (Law B) :=
  (parts_law hB ht hf i).symm.comp
    (show Measurable (fun p : Stopped ↦ (p.1:ℝ)) from
      measurable_coe_nnreal_real.comp measurable_fst)

theorem clock_real (τ : Restart.Path → ℝ≥0∞) (k : ℕ) (x : Restart.Path) :
    (clock τ x k:ℝ) = ∑ i ∈ range k, elapsed τ i x := by
  simp only [clock,elapsed,NNReal.coe_sum]

theorem clock_meas (ht : Stop τ) (k : ℕ) : Measurable (fun x ↦ clock τ x k) :=
  Finset.measurable_fun_sum _ fun i _ ↦ (parts_meas ht i).fst

theorem stop_horizon (hB : BrownianMesh X μ B) (ht : Stop τ)
    (hf : ∀ᵐ x ∂Law B, τ x ≠ ∞)
    (hs : ∀ u : ℝ, 1 ≤ u → (Law B).real {x | u < (τ x).toReal} ≤ C / u^(1/3:ℝ))
    (hη : 0 < η) :
    ∃ A : ℕ, 0 < A ∧ ∀ k : ℕ, 0 < k →
      (Law B).real {x | (A:ℝ)*k^3 < (clock τ x k:ℝ)} ≤ η := by
  obtain ⟨A,hA,h⟩ := duration_horizon (elapsed_law hB ht hf) (elapsed_meas ht) hs hη
  refine ⟨A,hA,fun k hk ↦ ?_⟩
  simp only [clock_real]
  exact h k hk

#print axioms stop_horizon
end
end KiwiLean.P5e.Bonus
