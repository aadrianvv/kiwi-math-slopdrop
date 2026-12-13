import KiwiLean.P6a.GridVolume
import Mathlib

/-! The exact integer-mesh reflection reduction for pair constraints.
Ties are the only excluded case: a unique most extreme vertex of a graph
without isolates must lie on the low side of the midpoint. -/
namespace KiwiLean.P6b
open KiwiLean.P6a Finset Filter
open scoped Topology
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def PairFeasible (G : SimpleGraph V) (K : ℕ) (x : V → ℕ) : Prop :=
  (∀ i, x i ≤ K) ∧ ∀ i j, G.Adj i j → x i + x j ≤ K

def edgeRadius (K x : ℕ) : ℕ := min x (K - x)

omit [Fintype V] [DecidableEq V] in
theorem extremal_is_low (G : SimpleGraph V) {K : ℕ} {x : V → ℕ} {i : V}
    (hx : PairFeasible G K x) (hi : ∃ j, G.Adj i j)
    (hu : ∀ j ≠ i, edgeRadius K (x i) < edgeRadius K (x j)) :
    x i = edgeRadius K (x i) := by
  obtain ⟨j,hj⟩ := hi
  by_contra hne
  have H := hu j hj.ne.symm
  have hxi := hx.1 i
  have hp := hx.2 i j hj
  unfold edgeRadius at *
  rw [min_eq_right (by omega : K-x i ≤ x i)] at H
  have hlt : K-x i < x j := H.trans_le (min_le_left _ _)
  omega

omit [Fintype V] [DecidableEq V] in
/-- Subtracting the unique extremal low coordinate preserves the smaller
pair problem exactly, with new cap K−2r on the residual coordinates. -/
theorem extremal_delete_feasible (G : SimpleGraph V) {K : ℕ} {x : V → ℕ} {i : V}
    (hx : PairFeasible G K x)
    (hu : ∀ j ≠ i, edgeRadius K (x i) ≤ edgeRadius K (x j)) :
    PairFeasible (dropVertex G i) (K - 2*edgeRadius K (x i))
      (fun j ↦ x j.val - edgeRadius K (x i)) := by
  set r := edgeRadius K (x i)
  have hlo (j : {j : V // j ≠ i}) : r ≤ x j.val :=
    (hu j.val j.property).trans (min_le_left _ _)
  have hhi (j : {j : V // j ≠ i}) : x j.val ≤ K-r := by
    have H := (hu j.val j.property).trans (min_le_right _ _)
    have hK := hx.1 j.val
    omega
  constructor
  · intro j
    change x j.val - r ≤ K - 2*r
    have H := hhi j
    omega
  · intro j k hjk
    change (x j.val-r)+(x k.val-r) ≤ K-2*r
    have H := hx.2 j.val k.val hjk
    have h₁ := hlo j
    have h₂ := hlo k
    omega

omit [Fintype V] in
/-- Each deletion case packs to the minimum coordinate and the smaller
pair assignment, with no information lost. -/
theorem extremal_recover {G : SimpleGraph V} {K : ℕ} {x y : V → ℕ} {i : V}
    (hx : PairFeasible G K x) (hy : PairFeasible G K y) (hi : ∃ j, G.Adj i j)
    (hu : ∀ j ≠ i, edgeRadius K (x i) < edgeRadius K (x j))
    (hv : ∀ j ≠ i, edgeRadius K (y i) < edgeRadius K (y j))
    (hr : edgeRadius K (x i) = edgeRadius K (y i))
    (he : ∀ j ≠ i, x j-edgeRadius K (x i) = y j-edgeRadius K (y i)) :
    x = y := by
  funext j
  by_cases hj : j=i
  · subst j
    exact (extremal_is_low G hx hi hu).trans (hr.trans (extremal_is_low G hy hi hv).symm)
  · have H := he j hj
    have hx' := (hu j hj).le.trans (min_le_left _ _)
    have hy' := (hv j hj).le.trans (min_le_left _ _)
    omega

#print axioms extremal_is_low
#print axioms extremal_delete_feasible
#print axioms extremal_recover
end
end KiwiLean.P6b
