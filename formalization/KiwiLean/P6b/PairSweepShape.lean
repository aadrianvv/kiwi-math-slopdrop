import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic

/-! Pairwise intersecting graph edges form a star or a triangle. -/
namespace KiwiLean.P6b

variable {V : Type}

/-- If there are no disjoint edges, every edge meets a common vertex,
or the entire nonempty support consists of exactly one triangle. -/
theorem pairwise_edge_shape (G : SimpleGraph V)
    (hG : ∃ a b, G.Adj a b)
    (hi : ∀ a b x y, G.Adj a b → G.Adj x y →
        x = a ∨ x = b ∨ y = a ∨ y = b) :
    (∃ c, ∀ x y, G.Adj x y → x = c ∨ y = c) ∨
      ∃ (a b c : V), G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
        ∀ x y, G.Adj x y →
          (x = a ∨ x = b ∨ x = c) ∧ (y = a ∨ y = b ∨ y = c) := by
  classical
  by_cases hh : ∃ c, ∀ x y, G.Adj x y → x = c ∨ y = c
  · exact Or.inl hh
  · right
    push Not at hh
    obtain ⟨a,b,hab⟩ := hG
    obtain ⟨x,y,hxy,hxa,hya⟩ := hh a
    obtain ⟨c,hbc,hca,hcb⟩ : ∃ c, G.Adj b c ∧ c ≠ a ∧ c ≠ b := by
      rcases hi a b x y hab hxy with e|e|e|e
      · exact False.elim (hxa e)
      · subst x
        exact ⟨y,hxy,hya,hxy.ne.symm⟩
      · exact False.elim (hya e)
      · subst y
        exact ⟨x,hxy.symm,hxa,hxy.ne⟩
    obtain ⟨x,y,hxy,hxb,hyb⟩ := hh b
    have H₁ : x = a ∨ y = a := by
      rcases hi a b x y hab hxy with h|h|h|h
      · exact Or.inl h
      · exact False.elim (hxb h)
      · exact Or.inr h
      · exact False.elim (hyb h)
    have H₂ : x = c ∨ y = c := by
      rcases hi b c x y hbc hxy with h|h|h|h
      · exact False.elim (hxb h)
      · exact Or.inl h
      · exact False.elim (hyb h)
      · exact Or.inr h
    have hac : G.Adj a c := by
      rcases H₁ with e|e <;> rcases H₂ with f|f
      · exact False.elim (hca (f.symm.trans e))
      · simpa only [e,f] using hxy
      · simpa only [e,f] using hxy.symm
      · exact False.elim (hca (f.symm.trans e))
    refine ⟨a,b,c,hab,hbc,hac.symm,fun x y hxy ↦ ⟨?_,?_⟩⟩
    · by_contra! h
      have hy : y = a ∨ y = b := by
        rcases hi a b x y hab hxy with hh|hh|hh|hh
        · exact False.elim (h.1 hh)
        · exact False.elim (h.2.1 hh)
        · exact Or.inl hh
        · exact Or.inr hh
      rcases hy with he|he
      · rcases hi b c x y hbc hxy with hh|hh|hh|hh
        · exact h.2.1 hh
        · exact h.2.2 hh
        · exact hab.ne (he.symm.trans hh)
        · exact hca (hh.symm.trans he)
      · rcases hi c a x y hac.symm hxy with hh|hh|hh|hh
        · exact h.2.2 hh
        · exact h.1 hh
        · exact hcb (hh.symm.trans he)
        · exact hab.ne (hh.symm.trans he)
    · by_contra! h
      have hx : x = a ∨ x = b := by
        rcases hi a b y x hab hxy.symm with hh|hh|hh|hh
        · exact False.elim (h.1 hh)
        · exact False.elim (h.2.1 hh)
        · exact Or.inl hh
        · exact Or.inr hh
      rcases hx with he|he
      · rcases hi b c y x hbc hxy.symm with hh|hh|hh|hh
        · exact h.2.1 hh
        · exact h.2.2 hh
        · exact hab.ne (he.symm.trans hh)
        · exact hca (hh.symm.trans he)
      · rcases hi c a y x hac.symm hxy.symm with hh|hh|hh|hh
        · exact h.2.2 hh
        · exact h.1 hh
        · exact hcb (hh.symm.trans he)
        · exact hab.ne (hh.symm.trans he)

#print axioms pairwise_edge_shape
end KiwiLean.P6b
