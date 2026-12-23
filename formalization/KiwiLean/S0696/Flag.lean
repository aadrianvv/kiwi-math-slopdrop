import KiwiLean.S0696.Genus

@[expose] public section

namespace KiwiLean.S0696

noncomputable section

variable {D : ℕ}

lemma s0696_cliqueFree_four (D : ℕ) : (s0696Graph D).CliqueFree 4 := by
  classical
  intro s hs
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ :=
    Finset.card_eq_four.mp hs.card_eq
  have hab' : (s0696Graph D).Adj a b := hs.isClique (by simp) (by simp) hab
  have hac' : (s0696Graph D).Adj a c := hs.isClique (by simp) (by simp) hac
  have had' : (s0696Graph D).Adj a d := hs.isClique (by simp) (by simp) had
  have hbc' : (s0696Graph D).Adj b c := hs.isClique (by simp) (by simp) hbc
  have hbd' : (s0696Graph D).Adj b d := hs.isClique (by simp) (by simp) hbd
  have hcd' : (s0696Graph D).Adj c d := hs.isClique (by simp) (by simp) hcd
  generalize hta : a.tag = ta
  generalize htb : b.tag = tb
  generalize htc : c.tag = tc
  generalize htd : d.tag = td
  cases ta <;> cases tb <;> cases tc <;> cases td <;>
    first
    | exact (adj_tag_ne hab' (hta.trans htb.symm)).elim
    | exact (adj_tag_ne hac' (hta.trans htc.symm)).elim
    | exact (adj_tag_ne had' (hta.trans htd.symm)).elim
    | exact (adj_tag_ne hbc' (htb.trans htc.symm)).elim
    | exact (adj_tag_ne hbd' (htb.trans htd.symm)).elim
    | exact (adj_tag_ne hcd' (htc.trans htd.symm)).elim

local instance flagNeighborDecidableEq (D : ℕ) (v : Vertex D (2 * D + 1)) :
    DecidableEq ((s0696Graph D).neighborSet v) := Classical.decEq _

lemma s0696_combinatorial_surface_data (D : ℕ) (hD : 4 ≤ D) :
    (s0696Graph D).CliqueFree 4 ∧ (s0696Graph D).Connected ∧
    (∀ v : Vertex D (2 * D + 1),
      ∃ (a : (s0696Graph D).neighborSet v)
        (p : ((s0696Graph D).induce ((s0696Graph D).neighborSet v)).Walk a a),
        p.IsHamiltonianCycle ∧ p.length = 2 * (deletedGrayVectors D).length) ∧
    (∀ u v : Vertex D (2 * D + 1), (s0696Graph D).Adj u v →
      ∃ t s : ValidOrderedTriangle D,
        t ≠ s ∧ Incident t u v ∧ Incident s u v ∧
        OrientedEdge t u v ∧ OrientedEdge s v u ∧
        ∀ r : ValidOrderedTriangle D, Incident r u v → r = t ∨ r = s) := by
  refine ⟨s0696_cliqueFree_four D, s0696Graph_connected D hD,
    s0696_induced_neighborSet_hamiltonianCycle D (by omega), ?_⟩
  intro u v huv
  exact s0696_edge_orientation huv (by omega)

end

end KiwiLean.S0696
