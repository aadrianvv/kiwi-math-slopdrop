import KiwiLean.R007.CausalRealization
import KiwiLean.R007.SparseCuspDecay
import KiwiLean.R007.SparseGridTimes
import KiwiLean.R007.SparseGramSum
/-! An actual sparse collection of n stationary observations, with Gram row sum bounded by 2. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a
open scoped NNReal ENNReal RealInnerProductSpace Topology

theorem sparse_normsum {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (n : ℕ) (nn : 0<n) :
    let p := fun i : Fin n => 8*n*i.val
    let z := fun i : Fin n => (hidden 0).load (p i)
    let X := fun i : Fin n => J (z i)
    ‖∑ i, X i‖^2 ≤ 2*n := by
  intro p z X
  have np : (0:ℝ) < n := by exact_mod_cast nn
  apply sparse_gram_sum_bound nn X
  intro i j
  rw [show ⟪X i,X j⟫ = covariance ((p j:ℝ)-(p i:ℝ)) from (J.inner_map_map _ _).trans (hidden_position _ _)]
  split_ifs with h
  · subst j
    simp [covariance,np.le]
  rw [zero_add]
  exact sparse_cusp_far n nn (sparse_times_far i j h)
#print axioms sparse_normsum
end KiwiLean.R007.Gaussian
