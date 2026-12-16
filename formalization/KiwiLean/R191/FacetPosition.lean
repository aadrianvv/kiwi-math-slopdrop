import KiwiLean.R191.SamplePosition
import KiwiLean.R191.FacetEvents

/-! # R191 §4: general position on all potential facet tuples

The defining labels and the fresh point are a subfamily of the same
iid vector. No conditioning on which facets are visible is required.
-/
set_option autoImplicit false

open MeasureTheory Set Module

noncomputable section
namespace KiwiLean.R191

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}

private def facetLabels (I : Finset (Fin n)) (k : Option I) : Fin (n+1) :=
  k.elim 0 (fun i => i.val.succ)

private theorem facetLabels_injective (I : Finset (Fin n)) :
    Function.Injective (facetLabels I) := by
  intro i j
  cases i with
  | none =>
    cases j with
    | none => exact fun _ => rfl
    | some j => exact fun h => (Fin.succ_ne_zero j.val h.symm).elim
  | some i =>
    cases j with
    | none => exact fun h => (Fin.succ_ne_zero i.val h).elim
    | some j => exact fun h => congrArg some (Subtype.ext (Fin.succ_injective _ h))

theorem ae_facetTuple_independent (μ : Measure E) [μ.IsAddHaarMeasure] (K : Set E)
    [SigmaFinite (μ.restrict K)] (n : ℕ) :
    ∀ᵐ z ∂(μ.restrict K).prod (iid (μ.restrict K) n), ∀ I : Finset (Fin n),
      I.card = finrank ℝ E → AffineIndependent ℝ (facetTuple I z) := by
  have hp := iid_cons_preserving (μ.restrict K) n
  filter_upwards [hp.quasiMeasurePreserving.ae (ae_indexed_general_position μ K (n+1))]
    with z hz
  intro I hI
  let f : Fin (n+1) → E := Fin.cons z.1 z.2
  let s := Finset.univ.image (facetLabels I)
  have hc : s.card ≤ finrank ℝ E + 1 := by
    refine Finset.card_image_le.trans ?_
    simp [hI]
  have hi : AffineIndepOn ℝ f (↑s) := hz s hc
  have hs : (s : Set (Fin (n+1))) = range (facetLabels I) := by simp [s]
  rw [hs, affineIndepOn_range_iff (facetLabels_injective I)] at hi
  have he : facetTuple I z = f ∘ facetLabels I := by
    funext k
    cases k <;> simp [facetTuple, f, facetLabels]
  rwa [he]

end KiwiLean.R191
end
