import KiwiLean.P6c.LayerTranspose
import KiwiLean.P6c.DegreeFeasibility
import KiwiLean.P6c.SectorSum

/-! A nested family with the same center degrees is a canonical maximizing
competitor for the fixed degrees, with its exact comparison count. -/
namespace KiwiLean.P6c
open Finset
noncomputable section

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [Fintype A] [Fintype C] [DecidableEq C] in
theorem nested_transposeLayer (N : B → Finset A)
    (hn : ∀ b c, N b ⊆ N c ∨ N c ⊆ N b) :
    ∀ a a', transposeLayer N a ⊆ transposeLayer N a' ∨
      transposeLayer N a' ⊆ transposeLayer N a := by
  intro a a'
  by_contra H
  push Not at H
  obtain ⟨b,hb,hb'⟩ := Finset.not_subset.mp H.1
  obtain ⟨c,hc,hc'⟩ := Finset.not_subset.mp H.2
  simp only [mem_transposeLayer] at hb hb' hc hc'
  exact (hn b c).elim (fun h ↦ hc' (h hb)) (fun h ↦ hb' (h hc))

omit [Fintype A] [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C] in
private theorem prefix_sizes_card_congr (N : A → Finset B) (N' : A → Finset C)
    (hd : ∀ a, (N a).card = (N' a).card) (L : List A) :
    ∀ M, prefixDegreeSizes N M L = prefixDegreeSizes N' M L := by
  induction L with
  | nil => simp [prefixDegreeSizes]
  | cons a L ih =>
    intro M
    have H : (fun a ↦ (N a).card) = (fun a ↦ (N' a).card) := funext hd
    simp [prefixDegreeSizes,H,ih]

/-- At fixed degrees the nested upper neighborhood structure determines
the normalized extension count exactly. This also applies if the number of
isolated leaves changes, since the count is normalized by the factorial. -/
theorem nested_counts_eq_of_degrees (N : A → Finset B) (N' : A → Finset C)
    (hn : ∀ a b, N a ⊆ N b ∨ N b ⊆ N a)
    (hn' : ∀ a b, N' a ⊆ N' b ∨ N' b ⊆ N' a)
    (hd : ∀ a, (N a).card = (N' a).card) :
    (layerExtensionCount N:ℚ)/(Fintype.card (A ⊕ B)).factorial =
      (layerExtensionCount N':ℚ)/(Fintype.card (A ⊕ C)).factorial := by
  rw [nested_layerExtension_fraction N hn,nested_layerExtension_fraction N' hn']
  apply Finset.sum_congr rfl
  intro σ _
  rw [prefix_sizes_card_congr N N' hd]

omit [Fintype A] [Fintype C] [DecidableEq B] [DecidableEq C] in
private theorem layerDegree_capacity (N : B → Finset A) (a : A) :
    layerDegree N a ≤ Fintype.card B := by
  classical
  rw [← transposeLayer_card]
  exact Finset.card_le_univ _

omit [Fintype C] [DecidableEq C] in
/-- Among all center–leaf graphs with the given degrees at the centers,
the nested interval family has at least as many extension orders. -/
theorem canonical_fixed_degree_domination (N : B → Finset A) :
    layerExtensionCount N ≤
      layerExtensionCount (canonicalNeighbors (Fintype.card B) (layerDegree N)) := by
  classical
  obtain ⟨G,hd,hn,he⟩ := exists_nested_dominating_extensions N
  let G' := transposeLayer G
  let H := canonicalNeighbors (Fintype.card B) (layerDegree N)
  have hc : ∀ a, (G' a).card = (H a).card := by
    intro a
    change (transposeLayer G a).card =
      (canonicalNeighbors (Fintype.card B) (layerDegree N) a).card
    rw [transposeLayer_card,hd a,canonicalNeighbors_card _ _ _ (layerDegree_capacity N a)]
  have heq := nested_counts_eq_of_degrees G' H (nested_transposeLayer G hn)
    (canonicalNeighbors_nested _ _) hc
  have Hcard : Fintype.card (A ⊕ B) = Fintype.card (A ⊕ Fin (Fintype.card B)) := by simp
  rw [← Hcard] at heq
  have hp : (0:ℚ) < (Fintype.card (A ⊕ B)).factorial := by positivity
  have hnum := le_antisymm ((div_le_div_iff_of_pos_right hp).mp heq.le)
    ((div_le_div_iff_of_pos_right hp).mp heq.ge)
  have heq' : layerExtensionCount G' = layerExtensionCount H := by exact_mod_cast hnum
  exact he.trans_eq ((layerExtensionCount_transpose G).symm.trans heq')

#print axioms nested_counts_eq_of_degrees
#print axioms canonical_fixed_degree_domination
end
end KiwiLean.P6c
