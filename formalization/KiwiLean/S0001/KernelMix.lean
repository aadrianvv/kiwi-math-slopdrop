import KiwiLean.S0001.KernelCompare
import KiwiLean.S0001.CutHeatStochastic

open scoped BigOperators Matrix Matrix.Norms.Operator Topology NNReal
open Matrix NormedSpace
namespace KiwiLean.S0001.KernelMix
open KernelBlock KernelCompare UniformizedSemigroup
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The uniform survival transfer follows from the actual killed semigroup's
comparison with unrestricted heat, and TV control for its [0,1] survival test. -/
theorem survival_after_stationary_success (P : V → V → ℝ) (B : Finset V) (w : V → ℝ)
    (hp : ∀ x z, 0 ≤ P x z) (hs : ∀ x, ∑ z, P x z = 1)
    (hw : ∑ x, w x = 1) (hstat : ∀ z, ∑ x, w x * P x z = w z)
    (s t : ℝ≥0)
    (hmix : ∀ x, totalVariation (fun z => kernel (Matrix.of P) s x z) w ≤ 1/4)
    (hstation : (∑ z, w z * (kernel (killedMatrix P B) t *ᵥ SetSeries.alive B) z) ≤ 1/2) :
    ∀ x, (kernel (killedMatrix P B) (s+t) *ᵥ SetSeries.alive B) x ≤ 3/4 := by
  intro x
  let f : V → ℝ := kernel (killedMatrix P B) t *ᵥ SetSeries.alive B
  have hfull := Cut.poisson_heat_stochastic (Matrix.of P) w hp hs hstat s
  have hmass : ∑ z, kernel (Matrix.of P) s x z = ∑ z, w z := by
    rw [hw]
    exact hfull.2.1 x
  have htest := test_expectation_le_tv (fun z => kernel (Matrix.of P) s x z) w f hmass
    (fun z => (survival_bounds P B hp hs t z).1)
    (fun z => (survival_bounds P B hp hs t z).2)
  have hmix' := (le_abs_self _).trans (htest.trans (hmix x))
  have hcmp := survival_le_after_mixing P B hp hs s t x
  change (kernel (killedMatrix P B) (↑s+↑t) *ᵥ SetSeries.alive B) x ≤ ∑ z, kernel (Matrix.of P) s x z * f z at hcmp
  change (∑ z, w z * f z) ≤ 1/2 at hstation
  linarith

/-- Finite continuous-time meeting/entrance estimate once unrestricted mixing
and the stationary killed-kernel success bound are established. -/
theorem mean_bound_of_stationary_success (P : V → V → ℝ) (B : Finset V) (w h : V → ℝ)
    (hp : ∀ x z, 0 ≤ P x z) (hs : ∀ x, ∑ z, P x z = 1)
    (hw : ∑ x, w x = 1) (hstat : ∀ z, ∑ x, w x * P x z = w z)
    (h0 : ∀ x, 0 ≤ h x) (hb : ∀ x ∈ B, h x = 0)
    (heq : h = SetSeries.alive B + SetSeries.step P B h)
    (s t : ℝ≥0)
    (hmix : ∀ x, totalVariation (fun z => kernel (Matrix.of P) s x z) w ≤ 1/4)
    (hstation : (∑ z, w z * (kernel (killedMatrix P B) t *ᵥ SetSeries.alive B) z) ≤ 1/2) :
    ∀ x, h x ≤ 4 * (↑s+↑t) := by
  exact kernel_block_bound P B h hp hs h0 hb heq (s+t)
    (survival_after_stationary_success P B w hp hs hw hstat s t hmix hstation)

end
end KiwiLean.S0001.KernelMix

#print axioms KiwiLean.S0001.KernelMix.mean_bound_of_stationary_success
