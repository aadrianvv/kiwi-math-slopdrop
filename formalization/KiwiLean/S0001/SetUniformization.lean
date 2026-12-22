import KiwiLean.S0001.Uniformization
import KiwiLean.S0001.SetSeries

open scoped BigOperators Topology
namespace KiwiLean.S0001.SetUniformization
open Uniformization
open SetSeries
open HittingSeries (evolve)
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A nonnegative Dirichlet solution is the expected step-count hitting time
of the uniformized chain divided by the clock rate. This proves summability
from finite Poisson solvability, without a separate uniform mixing hypothesis. -/
theorem uniformization_hitting_series (a : V → V → ℝ) (w h : V → ℝ) (r : ℝ) (B : Finset V)
    (ha : ∀ x z, 0 ≤ a x z) (hw : ∀ x, 0 < w x) (hr : 0 < r)
    (hcap : ∀ x, ∑ z, a x z ≤ r * w x)
    (h0 : ∀ x, 0 ≤ h x) (hy : ∀ y ∈ B, h y = 0)
    (heq : ∀ x ∉ B, (∑ z, a x z * (h x - h z)) = w x) (x : V) :
    HasSum (fun n => (evolve (step (transition a w r) B) n (alive B) x) / r) (h x) := by
  let g : V → ℝ := fun z => r * h z
  have g0 : 0 ≤ g := by intro z; exact mul_nonneg hr.le (h0 z)
  obtain ⟨u, _, humax⟩ := Finset.exists_max_image Finset.univ g ⟨x, Finset.mem_univ _⟩
  have gh : g ≤ g u • alive B := by
    intro z; by_cases hz : z ∈ B
    · simp [g, hy z hz, alive, hz]
    · simpa [alive, hz] using humax z (Finset.mem_univ _)
  have geq : g = alive B + step (transition a w r) B g := by
    ext z
    by_cases hz : z ∈ B
    · simp [g, hy z hz, alive, step_apply, hz]
    · simp only [g, Pi.add_apply, alive, step_apply, hz, ite_false]
      rw [row_action a w h r z hr.ne' (hw z).ne', heq z hz, div_self (hw z).ne']
      ring
  have hs := survival_series_eq (transition a w r) B g (g u)
      (transition_nonnegative a w r ha hw hr hcap) g0 gh geq x
  convert hs.div_const r using 1
  · simp [g, hr.ne']

end
end KiwiLean.S0001.SetUniformization

#print axioms KiwiLean.S0001.SetUniformization.uniformization_hitting_series
