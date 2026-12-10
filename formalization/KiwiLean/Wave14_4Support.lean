module
public import KiwiLean.Wave14_4Det
public import KiwiLean.Wave14_4Links
public import KiwiLean.Wave14_4Sign

@[expose] public section
namespace KiwiLean.Wave14_4

def vertexLabels (F : FacetFamily) : Facet := F.biUnion id

/-- Necessary homogeneous supporting-hyperplane data for one simplex facet. -/
structure SupportedFacet {r : ℕ} (p : ℤ → Fin r → ℝ) (vertices f : Facet) : Prop where
  independent : LinearIndependent ℝ (fun v : f => p v)
  support : ∃ L : (Fin r → ℝ) →ₗ[ℝ] ℝ, (∀ v ∈ f, L (p v) = 0) ∧
    ∀ v ∈ vertices, v ∉ f → 0 < L (p v)

/-- A family of facets simultaneously supported by one vector configuration. -/
def HasSupportingFacets (r : ℕ) (F : FacetFamily) : Prop :=
  ∃ p : ℤ → Fin r → ℝ, ∀ f ∈ F, SupportedFacet p (vertexLabels F) f

theorem ordered_det_eq {r : ℕ} (p : ℤ → Fin r → ℝ) (xs : List ℤ)
    (hl : xs.length = r) (hd : xs.Nodup) :
    orderedBracket (detBracket p) xs = detBracket p xs := by
  rw [detBracket_sort p xs hl hd]
  cases hs : sortPositive xs <;> simp [orderedBracket,hs]

theorem threeTerm_det {d : ℕ} (p : ℤ → Fin (d+2) → ℝ) : ThreeTerm d (detBracket p) := by
  intro I hI a b c e hd
  have pair {x y : ℤ} (hs : [x,y].Sublist [a,b,c,e]) :
      orderedBracket (detBracket p) (I++[x,y]) = detBracket p (I++[x,y]) :=
    ordered_det_eq p _ (by simp [hI]) (hd.sublist (hs.append_left I))
  rw [pair (x := a) (y := b) (by solve_by_elim (maxDepth := 7) [List.Sublist.cons, List.Sublist.cons_cons, List.nil_sublist]),
    pair (x := c) (y := e) (by solve_by_elim (maxDepth := 7) [List.Sublist.cons, List.Sublist.cons_cons, List.nil_sublist]),
    pair (x := a) (y := c) (by solve_by_elim (maxDepth := 7) [List.Sublist.cons, List.Sublist.cons_cons, List.nil_sublist]),
    pair (x := b) (y := e) (by solve_by_elim (maxDepth := 7) [List.Sublist.cons, List.Sublist.cons_cons, List.nil_sublist]),
    pair (x := a) (y := e) (by solve_by_elim (maxDepth := 7) [List.Sublist.cons, List.Sublist.cons_cons, List.nil_sublist]),
    pair (x := b) (y := c) (by solve_by_elim (maxDepth := 7) [List.Sublist.cons, List.Sublist.cons_cons, List.nil_sublist])]
  exact detBracket_plucker p I hI a b c e

#print axioms threeTerm_det
end KiwiLean.Wave14_4
