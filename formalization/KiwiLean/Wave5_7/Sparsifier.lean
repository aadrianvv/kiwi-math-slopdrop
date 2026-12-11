import KiwiLean.Wave5_7.Pieces

namespace KiwiLean.Wave5_7

open Relation Finset
variable {V E I : Type*} [Fintype V] [Fintype I] [DecidableEq I]
  (ends : E → V × V) (part : E → I)

/-- Preserving exact Steiner optima, with every optimum represented by an
edge subset containing a connected subgraph on the requested terminals. -/
def Preserves (S K : Finset E) (X : Finset V) : Prop :=
  K ⊆ S ∧ ∀ A ⊆ X, ∃ U ⊆ K, connects ends U A ∧
    ∀ B ⊆ S, connects ends B A → U.card ≤ B.card

omit [Fintype V] in
theorem connects_subterminals {S : Finset E} {A X : Finset V} (h : A ⊆ X)
    (hX : connects ends S X) : connects ends S A := by
  intro a ha b hb
  exact hX a (h ha) b (h hb)

theorem retainParts_preserves (S : Finset E) (core : Finset I) (A : I → Finset V)
    (X : Finset V) (L : ℕ) {F : Finset E} (hF : F ⊆ S) (hL : F.card ≤ L)
    (hConn : connects ends F X)
    (hShared : ∀ i j x y z, i ≠ j →
      subEdge ends (partEdges part S i) x y → subEdge ends (partEdges part S j) y z →
      y ∈ A i ∧ y ∈ A j)
    (hTerm : ∀ i x y, subEdge ends (partEdges part S i) x y →
      (x ∈ X → x ∈ A i) ∧ (y ∈ X → y ∈ A i)) :
    Preserves ends S (retainParts ends part S core A L) X := by
  refine ⟨retainParts_subset ends part S core A L,?_⟩
  intro B hB
  let T := best ends S B L
  have H := best_spec ends hF (connects_subterminals ends hB hConn) hL
  have hTL := H.2.2.trans hL
  let U := replaceParts ends part T S core A L
  refine ⟨U, replaceParts_subset ends part H.1 core A L,
    replaceParts_connects ends part H.1 hTL core A B hShared ?_ H.2.1, ?_⟩
  · intro i x y he
    have H := hTerm i x y he
    exact ⟨fun hx => H.1 (hB hx),fun hy => H.2 (hB hy)⟩
  · intro C hC hConnC
    apply (replaceParts_card ends part H.1 hTL core A).trans
    by_cases h : C.card ≤ L
    · exact (best_spec ends hC hConnC h).2.2
    · exact hTL.trans (le_of_not_ge h)

/-- Quantitative sparsification from a finite partition into core pieces and
small-interface pieces. The tree-decomposition argument supplies the
partition and its numerical bounds; no treewidth hypothesis is hidden here. -/
theorem exact_sparsifier_of_partition (S : Finset E) (core : Finset I) (A : I → Finset V)
    (X : Finset V) (L M W m n : ℕ) {F : Finset E} (hF : F ⊆ S) (hL : F.card ≤ L)
    (hConn : connects ends F X)
    (hShared : ∀ i j x y z, i ≠ j →
      subEdge ends (partEdges part S i) x y → subEdge ends (partEdges part S j) y z →
      y ∈ A i ∧ y ∈ A j)
    (hTerm : ∀ i x y, subEdge ends (partEdges part S i) x y →
      (x ∈ X → x ∈ A i) ∧ (y ∈ X → y ∈ A i))
    (hCore : ∀ i ∈ core, (partEdges part S i).card ≤ M)
    (hOther : ∀ i ∉ core, (A i).card ≤ W)
    (hm : core.card ≤ m) (hn : Fintype.card I - core.card ≤ n) :
    ∃ K, Preserves ends S K X ∧ K.card ≤ m*M + n*(2^W*L) := by
  refine ⟨retainParts ends part S core A L,
    retainParts_preserves ends part S core A X L hF hL hConn hShared hTerm,?_⟩
  exact (retainParts_card ends part S core A L M W hCore hOther).trans
    (Nat.add_le_add (Nat.mul_le_mul_right M hm) (Nat.mul_le_mul_right _ hn))

#print axioms exact_sparsifier_of_partition
end KiwiLean.Wave5_7
