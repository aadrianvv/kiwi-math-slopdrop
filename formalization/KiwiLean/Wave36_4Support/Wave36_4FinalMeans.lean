module

public import KiwiLean.Wave36_4Support.Wave36_4Means
public import KiwiLean.Wave36_4Support.Wave36_4Uniform
public import KiwiLean.Wave36_4Support.Wave36_4Tagged

@[expose] public section

open scoped Topology
open Filter MeasureTheory Set Real
namespace KiwiLean.Wave36_4

/-- The expected least first value in genuine uniform permutations
converges to the Euler–Gompertz integral. Inputs describe the coupling,
classical mean-LIS asymptotics, and the survival law from the separate
tagged-particle argument. Domination by the rightmost statistic follows
from permutation inversion and is not an extra probability assumption. -/
theorem uniform_minimum_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (σ : ∀ n : ℕ, Ω → PermSample n)
    (hσ : ∀ n, AEMeasurable (σ n) μ) (hU : ∀ n, μ.map (σ n) = uniformPerm n)
    (R Y : Ω → ℝ) (hR : Integrable R μ) (hY : Integrable Y μ)
    (hr : 0 ≤ᵐ[μ] R) (hy : 0 ≤ᵐ[μ] Y) (hER : (∫ ω, R ω ∂μ) = 1)
    (hRa : ∀ᵐ ω ∂μ, Tendsto (fun n => (permutationPair n (σ n ω)).1) atTop (𝓝 (R ω)))
    (hYa : ∀ᵐ ω ∂μ, Tendsto (fun n => (permutationPair n (σ n ω)).2) atTop (𝓝 (Y ω)))
    (hS : ∀ y : ℝ, 0 < y → μ.real {ω | y < Y ω} = exp (-y)/(1+y))
    (hc : Antitone (fun n => expectedLengthLIS (n+1)-expectedLengthLIS n))
    (hf : Tendsto (fun n => expectedLengthLIS n/Real.sqrt n) atTop (𝓝 2)) :
    Tendsto (fun n => ∫ s, (permutationPair n s).2 ∂uniformPerm n) atTop
      (𝓝 (∫ y : ℝ in Ioi 0, exp (-y)/(1+y))) := by
  let Rn : ℕ → Ω → ℝ := fun n ω => (permutationPair n (σ n ω)).1
  let Yn : ℕ → Ω → ℝ := fun n ω => (permutationPair n (σ n ω)).2
  let An : ℕ → Ω → ℝ := fun n ω => permutationUpper n (σ n ω)
  have HI (n : ℕ) (g : PermSample n → ℝ) : Integrable (g ∘ σ n) μ := by
    have hg : Measurable g := .of_discrete
    rw [← integrable_map_measure hg.aestronglyMeasurable (hσ n), hU]
    exact Integrable.of_finite
  have HMean (n : ℕ) (g : PermSample n → ℝ) :
      (∫ ω, g (σ n ω) ∂μ) = ∫ s, g s ∂uniformPerm n := by
    have hg : Measurable g := .of_discrete
    rw [← integral_map (hσ n) hg.aestronglyMeasurable,hU]
  have HLaw (n : ℕ) : μ.map (An n) = μ.map (Rn n) := by
    have hA : Measurable (permutationUpper n) := .of_discrete
    have hB : Measurable (fun s => (permutationPair n s).1) := .of_discrete
    change μ.map (permutationUpper n ∘ σ n) =
      μ.map ((fun s => (permutationPair n s).1) ∘ σ n)
    rw [← AEMeasurable.map_map_of_aemeasurable hA.aemeasurable (hσ n),
      ← AEMeasurable.map_map_of_aemeasurable hB.aemeasurable (hσ n), hU, permutationUpper_map]
  have HMeanR : Tendsto (fun n => ∫ ω, Rn n ω ∂μ) atTop (𝓝 (∫ ω, R ω ∂μ)) := by
    rw [hER]
    apply (uniformPerm_first_mean_tendsto hc hf).congr
    intro n
    exact (HMean n (fun s => (permutationPair n s).1)).symm
  have H := coupled_first_value_means (μ := μ) Rn Yn An R Y
    (fun n => HI n (fun s => (permutationPair n s).1))
    (fun n => HI n (fun s => (permutationPair n s).2))
    (fun n => HI n (permutationUpper n)) hR hY
    (fun n => .of_forall (fun _ => by dsimp [Rn,permutationPair]; positivity))
    (fun n => .of_forall (fun _ => by dsimp [Yn,permutationPair]; positivity))
    (fun n => .of_forall (fun _ => by dsimp [An,permutationUpper]; positivity))
    hr hy hRa hYa
    (fun n => .of_forall (fun ω => div_le_div_of_nonneg_right
      (by exact_mod_cast maximumValue_dominates_minimum (σ n ω)) (sqrt_nonneg _)))
    HLaw HMeanR
  rwa [mean_of_survival hY hy hS, show (fun n => ∫ ω, Yn n ω ∂μ) =
      (fun n => ∫ s, (permutationPair n s).2 ∂uniformPerm n) from
        funext (fun n => HMean n (fun s => (permutationPair n s).2))] at H

#print axioms uniform_minimum_mean
end KiwiLean.Wave36_4
