module

public import KiwiLean.S0696.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

namespace KiwiLean.S0696

noncomputable section

variable {D : ℕ}

local instance rankedNeZero (D : ℕ) : NeZero (2 * D + 1) := ⟨by omega⟩

local instance edgeLayerTagFintype : Fintype LayerTag where
  elems := {.A, .B, .D}
  complete := by
    intro x
    cases x <;> simp

local instance coordWithSumRankedFintype (D : ℕ) (s : ZMod (2 * D + 1)) :
    Fintype (coordWithSum D (2 * D + 1) s) := by
  classical
  exact Fintype.ofFinite _

local instance vertexRankedFintype (D : ℕ) : Fintype (Vertex D (2 * D + 1)) :=
  Fintype.ofEquiv _ (vertexEquiv D (2 * D + 1)).symm

local instance graphAdjDecidable (D : ℕ) : DecidableRel (s0696Graph D).Adj := by
  classical
  exact Classical.decRel _

local instance neighborDecidableEq (D : ℕ) (v : Vertex D (2 * D + 1)) :
    DecidableEq ((s0696Graph D).neighborSet v) :=
  Classical.decEq _

lemma card_neighborSet_aRoot (D : ℕ) (x : Fin D → ZMod (2 * D + 1))
    (hx : coordSum x = 0) (hD : 3 ≤ D) :
    Fintype.card ((s0696Graph D).neighborSet (aRoot D x hx)) =
      2 * (deletedGrayVectors D).length := by
  have h := (actualALinkWalk_isHamiltonianCycle D x hx hD).length_eq
  rw [actualALinkWalk_length D x hx hD] at h
  exact h.symm

lemma card_neighborSet_bRoot (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = permSum D (2 * D + 1)) (hD : 3 ≤ D) :
    Fintype.card ((s0696Graph D).neighborSet (bRoot D y hy)) =
      2 * (deletedGrayVectors D).length := by
  have h := (actualBLinkWalk_isHamiltonianCycle D y hy hD).length_eq
  rw [actualBLinkWalk_length D y hy hD] at h
  exact h.symm

lemma card_neighborSet_dRoot (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = 2 * permSum D (2 * D + 1)) (hD : 3 ≤ D) :
    Fintype.card ((s0696Graph D).neighborSet (dRoot D y hy)) =
      2 * (deletedGrayVectors D).length := by
  have h := (actualDLinkWalk_isHamiltonianCycle D y hy hD).length_eq
  rw [actualDLinkWalk_length D y hy hD] at h
  exact h.symm

lemma degree_aRoot (D : ℕ) (x : Fin D → ZMod (2 * D + 1))
    (hx : coordSum x = 0) (hD : 3 ≤ D) :
    (s0696Graph D).degree (aRoot D x hx) = 2 * (deletedGrayVectors D).length := by
  change ((s0696Graph D).neighborFinset (aRoot D x hx)).card = _
  rw [← Fintype.card_of_subtype ((s0696Graph D).neighborFinset (aRoot D x hx))
    (SimpleGraph.mem_neighborFinset (s0696Graph D) (aRoot D x hx))]
  exact card_neighborSet_aRoot D x hx hD

lemma degree_bRoot (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = permSum D (2 * D + 1)) (hD : 3 ≤ D) :
    (s0696Graph D).degree (bRoot D y hy) = 2 * (deletedGrayVectors D).length := by
  change ((s0696Graph D).neighborFinset (bRoot D y hy)).card = _
  rw [← Fintype.card_of_subtype ((s0696Graph D).neighborFinset (bRoot D y hy))
    (SimpleGraph.mem_neighborFinset (s0696Graph D) (bRoot D y hy))]
  exact card_neighborSet_bRoot D y hy hD

lemma degree_dRoot (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = 2 * permSum D (2 * D + 1)) (hD : 3 ≤ D) :
    (s0696Graph D).degree (dRoot D y hy) = 2 * (deletedGrayVectors D).length := by
  change ((s0696Graph D).neighborFinset (dRoot D y hy)).card = _
  rw [← Fintype.card_of_subtype ((s0696Graph D).neighborFinset (dRoot D y hy))
    (SimpleGraph.mem_neighborFinset (s0696Graph D) (dRoot D y hy))]
  exact card_neighborSet_dRoot D y hy hD

lemma degree_s0696Graph_vertex (D : ℕ) (hD : 3 ≤ D) (v : Vertex D (2 * D + 1)) :
    (s0696Graph D).degree v = 2 * (deletedGrayVectors D).length := by
  rcases v with ⟨tag, y, hy⟩
  cases tag with
  | A =>
    let hy0 : coordSum y = 0 := by simpa [layerSum] using hy
    have hv : (⟨.A, y, hy⟩ : Vertex D (2 * D + 1)) = aRoot D y hy0 := by
      rw [aRoot, Vertex.mk.injEq]
      exact ⟨rfl, rfl⟩
    rw [hv]
    exact degree_aRoot D y hy0 hD
  | B =>
    let hy0 : coordSum y = permSum D (2 * D + 1) := by simpa [layerSum] using hy
    have hv : (⟨.B, y, hy⟩ : Vertex D (2 * D + 1)) = bRoot D y hy0 := by
      rw [bRoot, Vertex.mk.injEq]
      exact ⟨rfl, rfl⟩
    rw [hv]
    exact degree_bRoot D y hy0 hD
  | D =>
    let hy0 : coordSum y = 2 * permSum D (2 * D + 1) := by simpa [layerSum] using hy
    have hv : (⟨.D, y, hy⟩ : Vertex D (2 * D + 1)) = dRoot D y hy0 := by
      rw [dRoot, Vertex.mk.injEq]
      exact ⟨rfl, rfl⟩
    rw [hv]
    exact degree_dRoot D y hy0 hD

lemma card_edge_s0696Graph (D : ℕ) (hD : 4 ≤ D) :
    (s0696Graph D).edgeFinset.card =
      3 * (2 * D + 1) ^ (D - 1) * (D.factorial - 1) := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (s0696Graph D)
  simp_rw [degree_s0696Graph_vertex D (by omega)] at hsum
  simp [card_s0696Graph_vertex D (by omega), length_deletedGrayVectors D (by omega)] at hsum
  ring_nf at hsum ⊢
  omega

end

end KiwiLean.S0696
