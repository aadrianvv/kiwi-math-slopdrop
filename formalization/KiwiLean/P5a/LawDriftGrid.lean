module

public import KiwiLean.P5a.LawDrift
public import KiwiLean.P5a.ChildSupport
public import KiwiLean.P5a.VarianceRegime

/-!
# From the selected array to the finite iteration law

In the dyadic regime the selected counts already satisfy the required
support, failure and second-moment bounds. The mean and score comparisons
concern the same child array.
-/

@[expose] public section
namespace KiwiLean.P5a.Query.Regime

open MeasureTheory ProbabilityTheory Real Finset Iteration

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Grid → Ω → ℕ}
  {k m a h j r : ℕ} {D δ ε s : ℝ} {T : ℕ → ℝ}

theorem localLaw_of_mean (w : Regime D k m a h δ)
    (hε : 0 < ε) (hδ : δ = ε * D ^ (-1 / 3 : ℝ))
    (hD : balanceThreshold 360000000 ε ≤ D) (h5 : 5 ≤ D)
    (hk : D ^ (2 / 5 : ℝ) ≤ k) (hk' : (k : ℝ) < 2 * D ^ (2 / 5 : ℝ))
    (hj : k = 2 ^ j) (hr : a = 2 ^ r)
    (hz : iIndepFun Z μ) (hm : ∀ p, Measurable (Z p))
    (hl : ∀ p l, μ.real {ω | Z p ω = l} = generationMass a l)
    (hmean : ((h : ℝ) * √((k : ℝ) * a * m * δ) / 192 - 10 * k * m / D ^ 10) / (k * a) ≤
      ∫ ω, (∑ i ∈ range k, ((w.window.child (threshold k m) (array Z ω) i : ℝ) / a - D)) /
        (k : ℝ) ∂μ)
    (hscore : (∫ ω, (∑ i ∈ range k, T (w.window.child (threshold k m) (array Z ω) i)) /
      (k : ℝ) ∂μ) ≤ s) :
    Nonempty (LocalLaw (√ε / 384) (9 * ε ^ 2) 1000 D s j r T) := by
  have : IsProbabilityMeasure μ := hz.isProbabilityMeasure
  exact w.localLaw_of_integrals hε hδ hD hk hk' hj hr
    (fun ω => w.window.child (threshold k m) (array Z ω)) (w.child_meas hm)
    (fun ω => w.child_le (array Z ω)) (fun ω => w.child_support h5 (array Z ω))
    (w.child_failure h5 hz hm hl) hmean (w.variance_bound hz hm hl) hscore

end KiwiLean.P5a.Query.Regime
