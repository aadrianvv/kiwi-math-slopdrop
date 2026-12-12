module

public import KiwiLean.SpeyerP2bcSupport.P2bBaseSupport
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

noncomputable def matroidBaseVertices {E : Type*} (M : Matroid E) : Set (E→ℝ) :=
  baseVector '' {B : Set E | M.IsBase B}

noncomputable def matroidBasePolytope {E : Type*} (M : Matroid E) : Set (E→ℝ) :=
  convexHull ℝ (matroidBaseVertices M)

private noncomputable def axisVector {E : Type*} (e : E) (i : E) : ℝ :=
  if i=e then 1 else 0

private theorem basis_axes {E : Type*} [Fintype E] (x : E→ℝ) :
    (∑ e,x e • axisVector e)=x := by
  classical
  ext j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,axisVector]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hne
    simp [hne.symm]
  · simp

theorem finite_rank_region_mem_base_polytope {E : Type*} [Fintype E] (M : Matroid E) (hg : M.E=univ)
    (x : E→ℝ) (h : ∀ F, subsetMass x F ≤ zRank M F) (ht : subsetMass x univ=zRank M univ) :
    x∈matroidBasePolytope M := by
  classical
  by_contra hn
  have K : (matroidBaseVertices M).Finite := (Set.toFinite {B : Set E | M.IsBase B}).image _
  obtain ⟨f,c,hs,hc⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (matroidBaseVertices M)) (K.isCompact_convexHull (𝕜 := ℝ)).isClosed hn
  let w (e : E) : ℝ := f (axisVector e)
  have f_eq (v : E→ℝ) : f v=∑ e,w e*v e := by
    conv_lhs => rw [←basis_axes v]
    simp only [map_sum,map_smul,smul_eq_mul,w]
    exact Finset.sum_congr rfl fun e _=>mul_comm (v e) (f (axisVector e))
  obtain ⟨B,hB,hgain⟩ := rankRegion_greedy_support_full M hg x w h ht
  have Bin : baseVector B ∈ convexHull ℝ (matroidBaseVertices M) :=
    subset_convexHull ℝ _ ⟨B,hB,rfl⟩
  rw [←f_eq,←f_eq] at hgain
  exact (not_lt_of_ge hgain) ((hs _ Bin).trans hc)

#print axioms finite_rank_region_mem_base_polytope
end KiwiLean.Speyer.Structure.Penultimate
