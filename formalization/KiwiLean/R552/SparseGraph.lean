import KiwiLean.R552.ActualSingleLoss
import KiwiLean.R552.ChangedEdges
import KiwiLean.R552.FiniteComparison

/-!
# Near-perfect matchings under sparse perturbations

SPARSE, the full finite proposition. The labels of the reference graph
are given by the two sides in each block. The comparison graph is any
regular simple graph on the same vertices, not necessarily bipartite.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552

variable {q d s k : ℕ} {G : SimpleGraph (BlockVertices q d)} [DecidableRel G.Adj]

open Sparse

private theorem perturbation_succ (hr : G.IsRegularOfDegree d)
    (hq : 0 < q) (hk : k+1+s = q*d) (hs : 3*s ≤ q*d)
    (h : Regime q d s (additions G (blockGraph q d)).card) :
    matchingCount G (k+1) < matchingCount (blockGraph q d) (k+1) := by
  let H := blockGraph q d
  let B := additions H G
  let L := additions G H
  have hd : 0 < d := by have := h.degree; omega
  refine finite_comparison B L (fun J : SizedMatching H (k+1) => J.1)
    (fun J : SizedMatching G (k+1) => J.1) hq hk hs h
    (equal_additions (blockGraph_regular q d) hr) rfl (common_edges G H (k+1)) ?_ ?_ ?_ ?_
  · intro e he
    exact correct_single_count hd (mem_additions.mp he).1 k
  · intro F hF
    rw [prescribed_self]
    have hu := prescribed_bound hd H (k+1) F
    rw [(mem_powersetCard.mp hF).2] at hu
    exact hu
  · intro e he
    rw [fiber_eq_prescribed (singleton_subset_iff.mpr he)]
    obtain ⟨he1,he2⟩ := mem_additions.mp he
    exact le_trans (by exact_mod_cast prescribed_single G H k e)
      (wrong_single_completion (by have := h.degree; omega) hs hk
        (G.not_isDiag_of_mem_edgeSet he1) he2)
  · intro F hF _
    rw [fiber_eq_prescribed hF]
    exact prescribed_bound hd G (k+1) F

theorem sparse_perturbation (hr : G.IsRegularOfDegree d) (hs : 3*s ≤ q*d)
    (h : 0 < ((G.edgeSet \ (blockGraph q d).edgeSet).ncard : ℝ) / d)
    (h' : ((G.edgeSet \ (blockGraph q d).edgeSet).ncard : ℝ) / d ≤
      1 / (4096 * (1 + (s : ℝ) / q))) :
    matchingCount G (q*d-s) < matchingCount (blockGraph q d) (q*d-s) := by
  have he : Regime q d s (additions G (blockGraph q d)).card := by
    rw [additions_card]; exact ⟨h,h'⟩
  have hq : 0 < q := by
    have hc : 0 < (additions G (blockGraph q d)).card := by
      by_contra! h0
      have := he.1
      simp [Nat.eq_zero_of_le_zero h0] at this
    obtain ⟨e,_⟩ := card_pos.mp hc
    rcases e with ⟨x,_⟩
    exact Fin.pos x.1
  have hd : 0 < d := by have := he.degree; omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (show q*d-s ≠ 0 by have := Nat.mul_pos hq hd; omega)
  rw [hk]
  exact perturbation_succ hr hq (by omega) hs he

#print axioms sparse_perturbation
end KiwiLean.R552
