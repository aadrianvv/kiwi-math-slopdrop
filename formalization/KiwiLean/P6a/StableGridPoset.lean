module

public import KiwiLean.P6a.StableGrid
public import KiwiLean.P6a.StableGridHull
public import Mathlib.Analysis.Convex.Topology

/-! The comparability graph identity over the reals follows by taking
limits of grid points in the closed convex hull. -/
@[expose] public section
namespace KiwiLean.P6a
open Finset Filter
open scoped Topology
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem isClosed_stablePolytope (G : SimpleGraph V) : IsClosed (stablePolytope G) := by
  apply Set.Finite.isClosed_convexHull
  let f (S : Finset V) (i : V) : ℝ := if i ∈ S then 1 else 0
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨S,_,rfl⟩
  exact ⟨S,rfl⟩

/-- On a comparability graph the nonnegative clique polytope is exactly the
convex hull of independent-set indicators. -/
theorem mem_stablePolytope_compGraph [PartialOrder V] {x : V → ℝ} :
    x ∈ stablePolytope (compGraph V) ↔ (∀ i, 0 ≤ x i) ∧ Feasible (compGraph V) x := by
  constructor
  · intro h
    obtain ⟨hn,hx⟩ := mem_stablePolytope.mp h
    exact ⟨hn,hx.clique_le⟩
  rintro ⟨hn,hx⟩
  let z (k : ℕ) (i : V) := ⌊x i * k⌋₊
  have ht : Tendsto (fun k : ℕ => fun i => (z k i : ℝ) / k) atTop (𝓝 x) :=
    tendsto_pi_nhds.mpr fun i => (tendsto_nat_floor_mul_div_atTop (hn i)).comp
      tendsto_natCast_atTop_atTop
  apply (isClosed_stablePolytope _).mem_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0] with k hk
  apply (mem_stableGrid_iff_div hk).mp
  rw [stableGrid_compGraph, mem_grid]
  intro S hs
  rw [← Nat.cast_le (α := ℝ), Nat.cast_sum]
  refine (sum_le_sum (fun i (_ : i ∈ S) =>
    Nat.floor_le (mul_nonneg (hn i) (Nat.cast_nonneg (α := ℝ) k)))).trans ?_
  rw [← sum_mul]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) (hx S hs)

end
end KiwiLean.P6a
