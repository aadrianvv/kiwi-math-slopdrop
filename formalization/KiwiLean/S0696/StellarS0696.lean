import KiwiLean.S0696.Stellar
import KiwiLean.S0696.Flag

@[expose] public section

namespace KiwiLean.S0696

open scoped Classical

noncomputable section

variable {α : Type*}

local instance stellarNeZero (D : ℕ) : NeZero (2 * D + 1) := ⟨by omega⟩

local instance stellarLayerTagFintype : Fintype LayerTag where
  elems := {.A, .B, .D}
  complete := by
    intro x
    cases x <;> simp

local instance stellarCoordWithSumFintype (D : ℕ) (s : ZMod (2 * D + 1)) :
    Fintype (coordWithSum D (2 * D + 1) s) := by
  classical
  exact Fintype.ofFinite _

local instance stellarVertexFintype (D : ℕ) : Fintype (Vertex D (2 * D + 1)) :=
  Fintype.ofEquiv _ (vertexEquiv D (2 * D + 1)).symm

local instance stellarBaseAdjDecidable (D : ℕ) : DecidableRel (s0696Graph D).Adj := by
  classical
  exact Classical.decRel _

local instance stellarAdjDecidable (G : SimpleGraph α) (u v : α) :
    DecidableRel (stellarGraph G u v).Adj := by
  classical
  exact Classical.decRel _

local instance stellarNeighborDecidableEq (G : SimpleGraph α) (v : α) :
    DecidableEq (G.neighborSet v) := Classical.decEq _

local instance stellarNestFintype (D : ℕ) (k : ℕ) :
    Fintype (Nest (Vertex D (2 * D + 1)) k) := nestFintype k

local instance stellarNestAdjDecidable (D : ℕ) (u v : Vertex D (2 * D + 1)) (k : ℕ) :
    DecidableRel (nestGraph (s0696Graph D) u v k).Adj := by
  classical
  exact Classical.decRel _

lemma exists_third_of_is3Clique {G : SimpleGraph α} {s : Finset α}
    (hs : G.IsNClique 3 s) {u v : α} (hu : u ∈ s) (hv : v ∈ s) (huv : u ≠ v) :
    ∃ x : α, s = {u, v, x} ∧ x ≠ u ∧ x ≠ v ∧ G.Adj u x ∧ G.Adj v x := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.mp hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact (huv rfl).elim
  · exact ⟨c, rfl, hac.ne', hbc.ne', hac, hbc⟩
  · exact ⟨b, by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
      hab.ne', hbc.ne, hab, hbc.symm⟩
  · exact ⟨c, by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
      hbc.ne', hac.ne', hbc, hac⟩
  · exact (huv rfl).elim
  · exact ⟨a, by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
      hab.ne, hac.ne, hab.symm, hac.symm⟩
  · exact ⟨b, by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
      hbc.ne, hab.ne', hbc.symm, hab⟩
  · exact ⟨a, by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
      hac.ne, hab.ne, hac.symm, hab.symm⟩
  · exact (huv rfl).elim

variable {D : ℕ}

lemma s0696_stellar_data {u v : Vertex D (2 * D + 1)}
    (huv : (s0696Graph D).Adj u v) (hD : 3 ≤ D) :
    ∃ x y : Vertex D (2 * D + 1),
      ((s0696Graph D).Adj u x ∧ (s0696Graph D).Adj v x) ∧
      ((s0696Graph D).Adj u y ∧ (s0696Graph D).Adj v y) ∧
      x ≠ y ∧ ¬(s0696Graph D).Adj x y ∧
      ∀ w, (s0696Graph D).Adj u w → (s0696Graph D).Adj v w → w = x ∨ w = y := by
  classical
  obtain ⟨t, s, hts, ht, hs, _hto, _hso, hunique⟩ := s0696_edge_orientation huv hD
  obtain ⟨x, htSet, hxu, hxv, hux, hvx⟩ :=
    exists_third_of_is3Clique (orderedTriangleFinset_is3Clique t hD) ht.1 ht.2 huv.ne
  obtain ⟨y, hsSet, hyu, hyv, huy, hvy⟩ :=
    exists_third_of_is3Clique (orderedTriangleFinset_is3Clique s hD) hs.1 hs.2 huv.ne
  have hxy : x ≠ y := by
    intro hxy
    apply hts
    apply Subtype.ext
    apply orderedTriangle_eq_of_finset_eq hD
    rw [htSet, hsSet, hxy]
  have hxyadj : ¬(s0696Graph D).Adj x y :=
    not_adj_of_two_common_of_cliqueFree_four (s0696Graph D) (s0696_cliqueFree_four D)
      huv hux huy hvx hvy hxy
  have hcommon : ∀ w, (s0696Graph D).Adj u w → (s0696Graph D).Adj v w →
      w = x ∨ w = y := by
    intro w huw hvw
    have htriple : (s0696Graph D).IsNClique 3 {u, v, w} :=
      SimpleGraph.is3Clique_triple_iff.mpr ⟨huv, huw, hvw⟩
    obtain ⟨r, hr⟩ := exists_validOrderedTriangle_of_is3Clique htriple hD
    have hrInc : Incident r u v := by
      change u ∈ orderedTriangleFinset r.1 ∧ v ∈ orderedTriangleFinset r.1
      rw [hr]
      simp
    rcases hunique r hrInc with hrt | hrs
    · subst r
      have hwmem : w ∈ orderedTriangleFinset t.1 := by
        rw [hr]
        simp
      rw [htSet] at hwmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwmem
      rcases hwmem with h | h | h
      · exact (huw.ne' h).elim
      · exact (hvw.ne' h).elim
      · exact Or.inl h
    · subst r
      have hwmem : w ∈ orderedTriangleFinset s.1 := by
        rw [hr]
        simp
      rw [hsSet] at hwmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwmem
      rcases hwmem with h | h | h
      · exact (huw.ne' h).elim
      · exact (hvw.ne' h).elim
      · exact Or.inr h
  exact ⟨x, y, ⟨hux, hvx⟩, ⟨huy, hvy⟩, hxy, hxyadj, hcommon⟩

lemma s0696_stellarEdgeData {u v : Vertex D (2 * D + 1)}
    (huv : (s0696Graph D).Adj u v) (hD : 3 ≤ D) :
    ∃ x y : Vertex D (2 * D + 1),
      StellarEdgeData (s0696Graph D) v u x y := by
  obtain ⟨x, y, hx, hy, hxy, hxyadj, hcommon⟩ := s0696_stellar_data huv hD
  exact ⟨x, y, stellarEdgeData_swap _ ⟨huv, hx, hy, hxy, hxyadj, hcommon⟩⟩

lemma s0696_stellar_counts {u v : Vertex D (2 * D + 1)}
    (huv : (s0696Graph D).Adj u v) (hD : 3 ≤ D) :
    (stellarGraph (s0696Graph D) u v).degree none = 4 ∧
    (stellarGraph (s0696Graph D) u v).edgeFinset.card =
      (s0696Graph D).edgeFinset.card + 3 ∧
    (stellarGraph (s0696Graph D) u v).CliqueFree 4 := by
  obtain ⟨x, y, hx, hy, hxy, hxyadj, hcommon⟩ := s0696_stellar_data huv hD
  exact ⟨degree_stellar_none (s0696Graph D) huv hx hy hxy hcommon,
    card_edgeFinset_stellar (s0696Graph D) huv hx hy hxy hcommon,
    cliqueFree_four_stellar (s0696Graph D) (s0696_cliqueFree_four D)
      huv hx hy hxy hxyadj hcommon⟩

lemma s0696_nestGraph_counts {u v : Vertex D (2 * D + 1)}
    (huv : (s0696Graph D).Adj u v) (hD : 3 ≤ D) (k : ℕ) :
    Fintype.card (Nest (Vertex D (2 * D + 1)) k) =
        Fintype.card (Vertex D (2 * D + 1)) + k ∧
      (nestGraph (s0696Graph D) u v k).edgeFinset.card =
        (s0696Graph D).edgeFinset.card + 3 * k ∧
      (nestGraph (s0696Graph D) u v k).CliqueFree 4 := by
  obtain ⟨x, y, h⟩ := s0696_stellarEdgeData huv hD
  exact nestGraph_spec (s0696Graph D) (s0696_cliqueFree_four D) h k

end

end KiwiLean.S0696
