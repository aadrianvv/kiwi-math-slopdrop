import KiwiLean.R412.SearchStock
import Mathlib.Tactic.FinCases

/-!
# R412: the discrete graph behind a numbered guess

The candidate topology is reconstructed solely from the numbered
endpoint tables and the two masks. Cutting a discarded edge at its
head makes a private pendant tip. Each long edge is then split into
three directed intervals, with two private intermediate vertices.
The two masks need not be valid for an arbitrary guess. The replay
below proves that this reconstruction agrees under the exact finite
numberings on the underlying geometric data. It supplies the discrete
incidence layer, not a length assignment or LP solver.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search

variable {V E : Type}

abbrev Cells (S : Finset E) := ↥S ⊕ ShapeOf.Seams S

/-- The cut operation leaves the original source and replaces only a
masked edge's target. -/
def severedDst [DecidableEq E] (dst : E → V) (T : Finset E) (e : E) : V ⊕ ↥T :=
  if h : e ∈ T then Sum.inr ⟨e,h⟩ else Sum.inl (dst e)

/-- Incidence of the short edges and the three consecutive long segments. -/
def pieceSrc (src : E → V) (S T : Finset E) : Cells S → ShapeOf.Nodes (V := V) S T
  | .inl e => .inl (.inl (src e))
  | .inr (l,0) => .inl (.inl (src l))
  | .inr (l,1) => .inr (l,false)
  | .inr (l,2) => .inr (l,true)

def pieceDst [DecidableEq E] (dst : E → V) (S T : Finset E) : Cells S → ShapeOf.Nodes (V := V) S T
  | .inl e => .inl (severedDst dst T e)
  | .inr (l,0) => .inr (l,false)
  | .inr (l,1) => .inr (l,true)
  | .inr (l,2) => .inl (severedDst dst T l)

namespace Shape

variable {h : ℕ} (b : Shape h)

abbrev Cells := Search.Cells b.short

def pieceSources : b.Cells → b.Nodes := pieceSrc b.2.2.1 b.short b.deleted

def pieceTargets : b.Cells → b.Nodes := pieceDst b.2.2.2.1 b.short b.deleted

end Shape

noncomputable section
namespace ShapeOf

variable [Fintype V] [Fintype E] [DecidableEq E] (src dst : E → V) (S T : Finset E) {h i : ℕ}
    (hv : Fintype.card V ≤ h) (he : Fintype.card E ≤ h) (hi : i ≤ h)

/-- The cells are numbered from the short mask and the seam labels. -/
def cellNames : Cells S ≃ (shape src dst S T hv he hi).Cells :=
  Equiv.sumCongr (maskEquiv (Fintype.equivFin E) S) (seamNames src dst S T hv he hi)

private theorem target_exact (e : E) :
    Equiv.sumCongr (Fintype.equivFin V) (maskEquiv (Fintype.equivFin E) T)
      (severedDst dst T e) =
    severedDst (shape src dst S T hv he hi).2.2.2.1
      (shape src dst S T hv he hi).deleted (Fintype.equivFin E e) := by
  change Equiv.sumCongr (Fintype.equivFin V) (maskEquiv (Fintype.equivFin E) T)
      (severedDst dst T e) =
      severedDst (Fintype.equivFin V ∘ dst ∘ (Fintype.equivFin E).symm)
        (T.map (Fintype.equivFin E).toEmbedding) (Fintype.equivFin E e)
  have hm : (Fintype.equivFin E e) ∈ T.map (Fintype.equivFin E).toEmbedding ↔ e ∈ T :=
    (masks src dst S T hv he hi e).2
  by_cases ht : e ∈ T
  · unfold severedDst
    rw [dite_eq_left ht, dite_eq_left (hm.mpr ht)]
    rfl
  · have hn := fun h' => ht (hm.mp h')
    unfold severedDst
    rw [dite_eq_right ht, dite_eq_right hn]
    simp [Equiv.sumCongr,Function.comp_apply]

/-- Both endpoint tables of the decoded guess commute with the finite
numberings, including old loops and parallel edges. -/
theorem pieces_exact (c : Cells S) :
    (shape src dst S T hv he hi).pieceSources (cellNames src dst S T hv he hi c) =
      nodeNames src dst S T hv he hi (pieceSrc src S T c) ∧
    (shape src dst S T hv he hi).pieceTargets (cellNames src dst S T hv he hi c) =
      nodeNames src dst S T hv he hi (pieceDst dst S T c) := by
  cases c with
  | inl e =>
    exact ⟨congrArg (fun z => Sum.inl (Sum.inl z))
      (incidence src dst S T hv he hi e.val).1,
      congrArg Sum.inl (target_exact src dst S T hv he hi e.val).symm⟩
  | inr s =>
    rcases s with ⟨l,k⟩
    fin_cases k
    · exact ⟨congrArg (fun z => Sum.inl (Sum.inl z))
        (incidence src dst S T hv he hi l.val).1,rfl⟩
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,congrArg Sum.inl (target_exact src dst S T hv he hi l.val).symm⟩

#print axioms pieces_exact
end ShapeOf
end
end KiwiLean.R412.Routing.Diagram.Search
