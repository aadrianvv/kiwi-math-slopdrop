module

public import KiwiLean.P6a.Poset
public import Mathlib.Order.Extension.Linear

/-! Transfer from undirected edit distance to oriented edit distance.
Count ordered pairs of disagreements between two relations.
For chains, restrict a linear extension to each part. -/
@[expose] public section
namespace KiwiLean.P6a
open Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V]

def differences (p q : V → V → Prop) : Finset (V × V) :=
  {xy : V × V | ¬ (p xy.1 xy.2 ↔ q xy.1 xy.2)}

lemma mem_differences {p q : V → V → Prop} {x y : V} :
    (x,y) ∈ differences p q ↔ ¬ (p x y ↔ q x y) := by
  simp [differences]

/-- Number of ordered pairs on which two relations differ. -/
def mismatch (p q : V → V → Prop) : ℕ := (differences p q).card

variable [PartialOrder V]

omit [Fintype V] in
lemma lin_lt {x y : V} (h : x < y) : toLinearExtension x < toLinearExtension y :=
  lt_of_le_of_ne (toLinearExtension.monotone h.le) h.ne

/-- Deleting all cross-part comparisons and completing each part to a chain
in a fixed linear extension costs at most the graph edit count. -/
theorem orient_chains (c : V → I) :
    ∃ o : LinearOrder V, mismatch (· < ·) (fun x y => c x = c y ∧ o.lt x y) ≤
      mismatch (compGraph V).Adj (fun x y => x ≠ y ∧ c x = c y) := by
  refine ⟨inferInstanceAs (LinearOrder (LinearExtension V)), card_le_card ?_⟩
  rintro ⟨x,y⟩ hxy
  refine mem_differences.mpr fun h => mem_differences.mp hxy ?_
  change (x < y ∨ y < x) ↔ x ≠ y ∧ c x = c y at h
  change x < y ↔ c x = c y ∧ toLinearExtension x < toLinearExtension y
  refine ⟨fun hlt => ⟨(h.mp (.inl hlt)).2, lin_lt hlt⟩, ?_⟩
  rintro ⟨he,hlt⟩
  exact (h.mpr ⟨fun he => hlt.ne (congrArg _ he),he⟩).resolve_right (fun hyx =>
    hlt.not_ge (lin_lt hyx).le)


omit [PartialOrder V] in
lemma mismatch_compl (G : SimpleGraph V) (c : V → I) :
    mismatch G.Adj (fun x y => x ≠ y ∧ c x = c y) =
      mismatch Gᶜ.Adj (fun x y => c x ≠ c y) := by
  apply congrArg Finset.card
  ext ⟨x,y⟩
  rw [mem_differences, mem_differences, G.compl_adj]
  by_cases h : x = y
  · subst y
    simp
  · simp [h, not_iff_not]

/-- A multipartite approximation of the complement gives a chain approximation
with the same ordered-pair error bound. -/
theorem orient_chains_compl (c : V → I) :
    ∃ o : LinearOrder V, mismatch (· < ·) (fun x y => c x = c y ∧ o.lt x y) ≤
      mismatch (compGraph V)ᶜ.Adj (fun x y => c x ≠ c y) := by
  rw [← mismatch_compl]
  exact orient_chains c

end
end KiwiLean.P6a
