module
public import KiwiLean.P5a.Mean
public import KiwiLean.P5a.Reversal

/-! An unconditional baseline for sign-symmetric increment laws. -/
@[expose] public section
namespace KiwiLean.P5a
open MeasureTheory ProbabilityTheory Real

theorem IID.sqrt_le_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (h : IID X μ) (hs : IdentDistrib (X 0) (-X 0) μ μ) (n : ℕ) :
    √n ≤ meanLis X μ n := by
  have hneg (i : ℕ) : IdentDistrib (X i) (-X i) μ μ :=
    ((h.law i 0).trans hs).trans ((h.law 0 i).comp measurable_neg)
  have hi : IdentDistrib (sample X) (fun ω => -sample X ω) μ μ :=
    IdentDistrib.pi (Y := fun i => -X i) hneg h.indep
      (h.indep.comp (fun _ => Neg.neg) (fun _ => measurable_neg))
  let F := fun x => (lis n x : ℝ)
  have he := hi.comp (show Measurable F from
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_lis n))
  have hF : Integrable (F ∘ sample X) μ := h.integrable_lis n
  have hg : ∀ ω, 2*√n ≤ (F ∘ sample X) ω + (F ∘ (fun ω => -sample X ω)) ω :=
    fun ω => by
      change 2*√n ≤ (lis n (sample X ω) : ℝ) + lis n (-sample X ω)
      linarith only [sqrt_le_mean_lis_neg n (sample X ω)]
  have hh := integral_mono (μ := μ) (integrable_const _) (hF.add (he.integrable_snd hF)) hg
  simp only [Pi.add_apply] at hh
  rw [integral_const,probReal_univ,one_smul,integral_add hF (he.integrable_snd hF),
    ← he.integral_eq] at hh
  change 2*√n ≤ meanLis X μ n + meanLis X μ n at hh
  linarith

end KiwiLean.P5a
