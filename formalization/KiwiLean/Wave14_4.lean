module

public import KiwiLean.Wave14_4Certificate3
public import KiwiLean.Wave14_4Certificate4
public import KiwiLean.Wave14_4Exposed
public import KiwiLean.Wave14_4Geometry
public import KiwiLean.Wave14_4Padding
public import KiwiLean.Wave14_4Relabel

/-! The finite sign obstructions and their retention hypotheses. Wave14_4Full
discharges both hypotheses and gives the unconditional classification.
The four finite inclusions concern the implemented facet recurrence at adjacent
indices. Fixed-face padding and contraction give the uniform descent. -/
@[expose] public section
namespace KiwiLean.Wave14_4
open Finset

/-- Computable finite check used in the replay; the inequalities are inclusion, so
extraneous facets in the sphere do not invalidate the obstruction. -/
def retainedTest (fs : List (List ℤ)) (d n : ℕ) : Bool :=
  let shared := lambdaFacets d n ∩ lambdaFacets d (n+1)
  fs.all (fun f => decide (f.toFinset ∈ shared))

private theorem base_obstruction {d n : ℕ} (hn : d+1 ≤ n) (fs : List (List ℤ)) (vs : List ℤ)
    (retain : retainedTest fs d n = true)
    (cert : ∀ B, ThreeTerm d B → FacetSides B fs vs → False)
    (lengths : ∀ f ∈ fs, f.Nodup ∧ f.length = d+1)
    (cover : ∀ v ∈ vs, ∃ f ∈ fs, v ∈ f)
    (existsFacet : fs ≠ []) (m : ℕ) (hm : n ≤ m) :
    (lambdaFacets d m).Nonempty ∧ ¬ HasSupportingFacets (d+2) (lambdaFacets d m) := by
  have both : ∀ f ∈ fs, f.toFinset ∈ lambdaFacets d n ∧ f.toFinset ∈ lambdaFacets d (n+1) := by
    simpa [retainedTest,List.all_eq_true] using retain
  have hf (f) (h : f ∈ fs) : f.toFinset ∈ lambdaFacets d m :=
    lambda_facet_retained_forever hn hm (both f h).1 (both f h).2
  have hv (v) (h : v ∈ vs) : v ∈ vertexLabels (lambdaFacets d m) := by
    obtain ⟨f,hf',hmem⟩ := cover v h
    exact mem_biUnion.mpr ⟨f.toFinset,hf _ hf',List.mem_toFinset.mpr hmem⟩
  obtain ⟨f,h⟩ := List.exists_mem_of_ne_nil fs existsFacet
  refine ⟨⟨_,hf _ h⟩,?_⟩
  rintro ⟨p,hp⟩
  exact cert (detBracket p) (threeTerm_det p) (facetSides_of_supported hp hf hv lengths)

theorem lambda_three_obstruction (retain : retainedTest retained3 3 5 = true) (m : ℕ)
    (hm : 5 ≤ m) : (lambdaFacets 3 m).Nonempty ∧ ¬ HasSupportingFacets 5 (lambdaFacets 3 m) :=
  base_obstruction (by decide) retained3 vertices3 retain no_brackets_3
    (by decide) (by decide) (by decide) m hm

theorem lambda_four_obstruction (retain : retainedTest retained4 4 6 = true) (m : ℕ)
    (hm : 6 ≤ m) : (lambdaFacets 4 m).Nonempty ∧ ¬ HasSupportingFacets 6 (lambdaFacets 4 m) :=
  base_obstruction (by decide) retained4 vertices4 retain no_brackets_4
    (by decide) (by decide) (by decide) m hm

theorem lambda_no_supported (h3 : retainedTest retained3 3 5 = true)
    (h4 : retainedTest retained4 4 6 = true) (d n : ℕ) (hd : 3 ≤ d) (hn : d+2 ≤ n) :
    (lambdaFacets d n).Nonempty ∧ ¬ HasSupportingFacets (d+2) (lambdaFacets d n) := by
  induction d using Nat.strong_induction_on generalizing n with
  | h d ih =>
    by_cases hthree : d=3
    · subst d
      exact lambda_three_obstruction h3 n hn
    by_cases hfour : d=4
    · subst d
      exact lambda_four_obstruction h4 n hn
    have hl := lambda_fixed_link (d := d-2) (n := n-2) (by omega) (by omega)
    rw [show d-2+2=d by omega, show n-2+2=n by omega] at hl
    obtain ⟨hne,lower⟩ := ih (d-2) (by omega) (n-2) (by omega) (by omega)
    have shifted : (shiftFamily (lambdaFacets (d-2) (n-2))).Nonempty :=
      hne.image (fun f => f.map padShift)
    have face := facetLink_nonempty_iff.mp (hl ▸ shifted)
    refine ⟨⟨face.choose,face.choose_spec.1⟩,fun h => lower ?_⟩
    apply supportingFacets_of_relabel padShift
    change HasSupportingFacets (d-2+2) (shiftFamily (lambdaFacets (d-2) (n-2)))
    rw [←hl]
    apply supportingFacets_link _ face
    simpa only [show ({-3,4} : Facet).card=2 by decide,show d-2+2+2=d+2 by omega] using h

theorem lambda_no_affine_realization (h3 : retainedTest retained3 3 5 = true)
    (h4 : retainedTest retained4 4 6 = true) (d n : ℕ) (hd : 3 ≤ d) (hn : d+2 ≤ n) :
    ¬ AffineFacetRealization (d+1) (lambdaFacets d n) :=
  fun h => (lambda_no_supported h3 h4 d n hd hn).2 h.supported

/-- Exact classification in the source range. The two executable premises verify only
membership of the listed facets at the two adjacent finite indices in each base dimension. -/
theorem lambda_polytopal_iff (h3 : retainedTest retained3 3 5 = true)
    (h4 : retainedTest retained4 4 6 = true) (d n : ℕ) (hd : 3 ≤ d) (hn : d+1 ≤ n) :
    ConvexBoundaryRealization (d+1) (lambdaFacets d n) ↔ n = d+1 := by
  constructor
  · intro h
    by_contra hne
    exact lambda_no_affine_realization h3 h4 d n hd (by omega) h.affineFacetRealization
  · rintro rfl
    exact lambda_initial_cross_convex_boundary d

#print axioms lambda_polytopal_iff
#print axioms lambda_three_obstruction
#print axioms lambda_four_obstruction
#print axioms lambda_no_supported
#print axioms lambda_no_affine_realization
end KiwiLean.Wave14_4
