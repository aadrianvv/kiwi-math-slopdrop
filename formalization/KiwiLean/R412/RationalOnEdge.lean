import KiwiLean.R412.RationalBalance
import KiwiLean.R412.StarReconstruction

/-!
# R412: recovering every balancing location with rational arithmetic

Every accepted name supplies a genuine location, in the closed edge,
and every admissible real location is reproduced exactly, ties included.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Perturbation.Exact.Cuts.Models

variable {V F K : Type*} [Fintype F] [Fintype K] {Q : Cuts V F} {P : SplitTree V F}
    (H : Q.Models P) (o : V) (leaf : K → V) (g : F) (a b : K)
    {z : F → ℚ} {w : F → ℝ} (hz : ∀ e, (z e:ℝ) = w e)

include H hz

theorem on_edge (h : Q.owns o leaf g a b z = true) :
    let t := (Q.point o leaf a b z (Q.u g):ℝ)
    0 ≤ t ∧ t ≤ P.cost g ∧
      ∃ s, Balanced P.metric leaf (P.radii o leaf w) a b s (P.onEdge g t) := by
  obtain ⟨s,p,hp,he,_⟩ := (H.owns_iff o leaf g a b hz).mp h
  dsimp only
  rw [H.u,H.point_eq o leaf a b hz hp]
  exact ⟨hp.vector.nonneg _,le_trans (le_add_of_nonneg_right (hp.vector.nonneg _))
    he.le,s,(P.on_edge_of_sum hp.vector he) ▸ hp⟩

theorem recovered {t : ℝ} {s : ℝ}
    (h : Balanced P.metric leaf (P.radii o leaf w) a b s (P.onEdge g t)) :
    Q.owns o leaf g a b z = true ∧ (Q.point o leaf a b z (Q.u g):ℝ) = t := by
  constructor
  · apply (H.owns_iff o leaf g a b hz).mpr
    refine ⟨s,_,h,?_,Set.mem_univ _⟩
    simp [SplitTree.onEdge,P.start,P.finish]
  rw [H.u,H.point_eq o leaf a b hz h]
  simp [SplitTree.onEdge,P.start]

#print axioms on_edge
#print axioms recovered
end KiwiLean.R412.Perturbation.Exact.Cuts.Models
