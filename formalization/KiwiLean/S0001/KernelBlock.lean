import KiwiLean.S0001.UniformizedSemigroup
import KiwiLean.S0001.PoissonBlock
import Mathlib.Analysis.Normed.Module.FiniteDimension

open scoped BigOperators Matrix Matrix.Norms.Operator Topology NNReal
open Matrix NormedSpace
namespace KiwiLean.S0001.KernelBlock
open UniformizedSemigroup PoissonBlock
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Evaluation of a matrix applied to a fixed vector is linear. -/
def actionEval (f : V → ℝ) (x : V) : Matrix V V ℝ →ₗ[ℝ] ℝ where
  toFun M := (M *ᵥ f) x
  map_add' A B := by simp [Matrix.add_mulVec]
  map_smul' c A := by simp [Matrix.smul_mulVec]

/-- The actual matrix exponential applied to any vector agrees with the
Poisson mixture of iterated killed transition operators. -/
theorem kernel_action_hasSum (P : V → V → ℝ) (B : Finset V) (f : V → ℝ)
    (lam : ℝ≥0) (x : V) :
    HasSum (fun n => weight lam n * HittingSeries.evolve (SetSeries.step P B) n f x)
      (((NormedSpace.exp ((lam : ℝ) • (killedMatrix P B - 1))) *ᵥ f) x) := by
  let L : Matrix V V ℝ →L[ℝ] ℝ := (actionEval f x).toContinuousLinearMap
  have hh := L.hasSum (exp_poisson (killedMatrix P B) (lam : ℝ))
  convert hh using 1
  · funext n
    simp [weight, L, actionEval, killedMatrix_pow_mulVec]
  · rfl

/-- Actual killed matrix semigroup survival bound on mean first entrance time.
The normalized first-step solution is measured in uniformization steps. -/
theorem kernel_block (P : V → V → ℝ) (B : Finset V) (h : V → ℝ) (H : ℝ)
    (hp : ∀ x z, 0 ≤ P x z) (hs : ∀ x, ∑ z, P x z = 1)
    (hH : h ≤ H • SetSeries.alive B)
    (heq : h = SetSeries.alive B + SetSeries.step P B h) (lam : ℝ≥0) (x : V) :
    h x ≤ lam + H * ((NormedSpace.exp ((lam : ℝ) • (killedMatrix P B - 1))) *ᵥ SetSeries.alive B) x := by
  have hb := block_poisson P B h H hp hs hH heq lam x
  rw [(kernel_action_hasSum P B (SetSeries.alive B) lam x).tsum_eq] at hb
  exact hb

/-- Uniform probability at least 1/4 of hitting the target in a block yields
mean time at most four block lengths, for the actual killed exponential. -/
theorem kernel_block_bound (P : V → V → ℝ) (B : Finset V) (h : V → ℝ)
    (hp : ∀ x z, 0 ≤ P x z) (hs : ∀ x, ∑ z, P x z = 1)
    (h0 : ∀ x, 0 ≤ h x) (hb : ∀ x ∈ B, h x = 0)
    (heq : h = SetSeries.alive B + SetSeries.step P B h) (lam : ℝ≥0)
    (hsurv : ∀ x, ((NormedSpace.exp ((lam : ℝ) • (killedMatrix P B - 1))) *ᵥ SetSeries.alive B) x ≤ 3/4) :
    ∀ x, h x ≤ 4 * (lam : ℝ) := by
  intro x
  obtain ⟨u, _, hu⟩ := Finset.exists_max_image Finset.univ h ⟨x, Finset.mem_univ _⟩
  have hH : h ≤ h u • SetSeries.alive B := by
    intro z; by_cases hz : z ∈ B
    · simp [SetSeries.alive, hz, hb z hz]
    · simpa [SetSeries.alive, hz] using hu z (Finset.mem_univ _)
  have hblk := kernel_block P B h (h u) hp hs hH heq lam u
  have hv := mul_le_mul_of_nonneg_left (hsurv u) (h0 u)
  linarith [hu x (Finset.mem_univ _)]

end
end KiwiLean.S0001.KernelBlock

#print axioms KiwiLean.S0001.KernelBlock.kernel_block_bound
