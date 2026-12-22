import KiwiLean.S0001.KernelCompare

open scoped BigOperators Matrix Matrix.Norms.Operator Topology NNReal
open Matrix NormedSpace
namespace KiwiLean.S0001.KernelGrid
open KernelBlock KernelCompare UniformizedSemigroup PoissonBlock
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The actual killed semigroup survival is zero everywhere on its target,
including at time zero. -/
theorem survival_target_zero (P : V → V → ℝ) (B : Finset V) (s : ℝ≥0) (x : V)
    (hx : x ∈ B) : (kernel (killedMatrix P B) s *ᵥ SetSeries.alive B) x = 0 := by
  have hzero : ∀ n : ℕ, HittingSeries.evolve (SetSeries.step P B) n (SetSeries.alive B) x = 0 := by
    intro n; cases n with
    | zero => simp [HittingSeries.evolve, SetSeries.alive, hx]
    | succ n => simp [HittingSeries.evolve, SetSeries.step_apply, hx]
  have he := kernel_action_hasSum P B (SetSeries.alive B) s x
  have hsum : (∑' n, weight s n * HittingSeries.evolve (SetSeries.step P B) n (SetSeries.alive B) x) = 0 := by
    simp [hzero]
  rw [he.tsum_eq] at hsum
  exact hsum

/-- Checking for a hit on finitely many grid times can only miss some actual
hits. Precisely, the actual killed exponential survival through n grid
intervals is bounded by the iterated unrestricted grid survival. The
right-hand side is Grid.miss for the full single-interval heat kernel. -/
theorem killed_le_grid_miss (P : V → V → ℝ) (B : Finset V)
    (hp : ∀ x z, 0 ≤ P x z) (hs : ∀ x, ∑ z, P x z = 1) (d : ℝ≥0) :
    ∀ (n : ℕ) (x : V),
      (kernel (killedMatrix P B) ((n : ℝ) * d) *ᵥ SetSeries.alive B) x ≤
        HittingSeries.evolve (SetSeries.step (fun i j => kernel (Matrix.of P) d i j) B) n (fun _ => 1) x := by
  intro n; induction n with
  | zero =>
    intro x
    simpa [HittingSeries.evolve] using (survival_bounds P B hp hs 0 x).2
  | succ n ih =>
    intro x
    have ht : (↑(n+1) : ℝ) * ↑d = ↑(d + (n : ℝ≥0)*d) := by push_cast; ring
    rw [ht]
    by_cases hx : x ∈ B
    · rw [survival_target_zero P B (d+(n:ℝ≥0)*d) x hx]
      simp [HittingSeries.evolve, SetSeries.step_apply, hx]
    · have hcmp := survival_le_after_mixing P B hp hs d ((n:ℝ≥0)*d) x
      apply hcmp.trans
      simp only [HittingSeries.evolve, SetSeries.step_apply, hx, ite_false]
      apply Finset.sum_le_sum
      intro z _
      apply mul_le_mul_of_nonneg_left _ (kernel_entry_nonneg (Matrix.of P) hp d x z)
      simpa only [NNReal.coe_mul, NNReal.coe_natCast] using ih z

end
end KiwiLean.S0001.KernelGrid

#print axioms KiwiLean.S0001.KernelGrid.killed_le_grid_miss
