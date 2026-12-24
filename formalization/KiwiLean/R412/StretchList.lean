import KiwiLean.R412.AverageStretch
import KiwiLean.R412.StretchWeights

/-!
# R412: the spanning-tree list from a weighted stretch algorithm

The oracle sees positive integer *demands*, while its output remains a
spanning tree with the original unweighted edges. The proof gives the
edgewise bound needed by the path-union estimate, simply by running
the integer update N times. No sampling from a tree distribution.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Stretch
open Markers Routing

variable {X J : Type*} {G : SimpleGraph X}

/-- One orientation per original edge suffices. -/
structure Edges (G : SimpleGraph X) (J : Type*) where
  src : J → X
  dst : J → X
  adj : ∀ j, G.Adj (src j) (dst j)
  covers : ∀ x y, G.Adj x y → ∃ j,
    (src j = x ∧ dst j = y) ∨ (src j = y ∧ dst j = x)

variable [Fintype J] (E : Edges G J) (pick : (J → ℕ) → SimpleGraph X)

def costs (w : J → ℕ) (j : J) := (pick w).dist (E.src j) (E.dst j)

structure Weighted (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  tree : ∀ w, (∀ j, 0 < w j) → (pick w).IsTree
  sub : ∀ w, (∀ j, 0 < w j) → pick w ≤ G
  total : ∀ w, (∀ j, 0 < w j) →
    ∑ j, (w j:ℝ)*costs E pick w j ≤ (∑ j, (w j:ℝ))*B

variable [Fintype X]

def trees (N : ℕ) (t : Fin N) :=
  pick (weight (costs E pick) (Fintype.card X) t.val)

variable {E pick} {B : ℝ} (h : Weighted E pick B)

include h

theorem Weighted.oracle (hg : G.Connected) :
    Oracle (costs E pick) (Fintype.card X) B := by
  refine ⟨Fintype.card_pos_iff.mpr hg.nonempty,h.nonneg,?_,h.total⟩
  intro w hw j
  obtain ⟨p,hp⟩ := (h.tree w hw).connected.exists_walk_length_eq_dist (E.src j) (E.dst j)
  unfold costs
  rw [← hp]
  exact ((p.isPath_of_length_eq_dist hp).length_lt).le

theorem Weighted.list (hg : G.Connected) {N : ℕ} (hN : 0 < N) :
    TreeList G (trees E pick N)
      (2*B + 2*(Fintype.card X:ℝ)*Real.log (Fintype.card J)/N) := by
  have H := h.oracle hg
  refine ⟨fun i => h.tree _ (weight_pos (costs E pick) H.size i.val),
    fun i => h.sub _ (weight_pos (costs E pick) H.size i.val),?_⟩
  intro x y hxy
  rw [Fintype.card_fin]
  obtain ⟨j,hj⟩ := E.covers x y hxy
  rcases hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact H.uniform j hN
  simp_rw [gd_sym _ (E.dst j) (E.src j)]
  exact H.uniform j hN

theorem Weighted.quadratic (hg : G.Connected) :
    let n := Fintype.card X
    TreeList G (trees E pick (n^2))
      (2*B + 2*(n:ℝ)*Real.log (Fintype.card J)/(n^2 : ℕ)) ∧
    ∀ t ≤ n^2, ∀ j, weight (costs E pick) n t j ≤ (2*n)^(n^2) := by
  have hn := Fintype.card_pos_iff.mpr hg.nonempty
  refine ⟨h.list hg (pow_pos hn _),fun t ht j => ?_⟩
  exact (weight_bound hn (h.oracle hg).cap t j).trans
    (Nat.pow_le_pow_right (by omega) ht)

end KiwiLean.R412.Stretch
