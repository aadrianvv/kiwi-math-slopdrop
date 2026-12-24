import KiwiLean.R191.IndexedVisibility
import KiwiLean.R191.HullFaces
import KiwiLean.R191.VisibleShells
import KiwiLean.R191.HullVolume
import KiwiLean.R191.FacetPosition

/-!
# R191 §5: from geometric face counts to the dyadic charge

Combine the affine perturbation lemma, exact hull/support count, the index
comparison and the almost-sure general-position statements. The estimate
is about the geometric face count itself, not an auxiliary statistic.
-/

set_option autoImplicit false
open MeasureTheory Finset Module
open scoped Classical

namespace KiwiLean.R191

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Number of i-dimensional exposed faces of the convex hull of a sample.
The empty hull has zero nonempty faces. -/
noncomputable def hullFaceCount (i : ℕ) (S : Set E) : ℝ :=
  (exposedFaces (convexHull ℝ S) i).ncard

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {K : Set E} {i n : ℕ}

theorem face_gain_le_shellMass (hvol : μ K = 1) (hn : finrank ℝ E + 1 ≤ n)
    (hi : i < finrank ℝ E) {z : E × (Fin n → E)} (hx : z.1 ∈ K) (hy : ∀ k, z.2 k ∈ K)
    (hinj : Function.Injective z.2)
    (hg : SampleGeneralPosition (insert z.1 (univ.image z.2)))
    (ha : ∀ I : Finset (Fin n), I.card = finrank ℝ E → AffineIndependent ℝ (facetTuple I z)) :
    |gain (hullFaceCount i) n z| ≤ (2:ℝ)^(finrank ℝ E + 1) * shellMass μ K (finrank ℝ E) z := by
  have hs : finrank ℝ E + 1 ≤ (univ.image z.2).card := by
    rwa [card_image_of_injective _ hinj,card_univ,Fintype.card_fin]
  have hchange := exposedFaces_change_le hg hs hi
  have hsize : ∀ I ∈ visibleIndexSets z.1 z.2, I.card = finrank ℝ E :=
    fun _ hI => (mem_visibleIndexSets.mp hI).1
  have hcharge := visible_card_le_shellMass μ hvol (by omega : 1 ≤ n) hx hy hsize
    (fun I hI => ha I (hsize I hI)) (fun _ hI => visibleIndexSets_cut hI)
  have hbound : ((visibleSupports (univ.image z.2) z.1).card : ℝ) ≤
      shellMass μ K (finrank ℝ E) z :=
    (Nat.cast_le.mpr (card_visibleSupports_le _ _)).trans hcharge
  have eq : (↑(univ.image z.2) : Set E) = Set.range z.2 := by simp
  rw [coe_insert,eq] at hchange
  exact hchange.trans (mul_le_mul_of_nonneg_left hbound (by positivity))

/-- The asserted almost-sure charge on the actual iid product law. -/
theorem ae_face_gain_le_shellMass (hK : MeasurableSet K) (hvol : μ K = 1)
    (hn : finrank ℝ E + 1 ≤ n) (hi : i < finrank ℝ E) :
    ∀ᵐ z ∂(μ.restrict K).prod (iid (μ.restrict K) n),
      |gain (hullFaceCount i) n z| ≤ (2:ℝ)^(finrank ℝ E + 1) * shellMass μ K (finrank ℝ E) z := by
  let : IsProbabilityMeasure (μ.restrict K) := ⟨by rw [Measure.restrict_apply_univ,hvol]⟩
  have hx : ∀ᵐ z ∂(μ.restrict K).prod (iid (μ.restrict K) n), z.1 ∈ K :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hK)
  have hy : ∀ᵐ z ∂(μ.restrict K).prod (iid (μ.restrict K) n), Set.range z.2 ⊆ K :=
    Measure.quasiMeasurePreserving_snd.ae (ae_iid_range_subset hK n)
  filter_upwards [hx,hy,ae_addOne_position μ K (by omega) n,ae_facetTuple_independent μ K n]
    with z hx' hy' hg ha
  exact face_gain_le_shellMass μ hvol hn hi hx' (Set.range_subset_iff.mp hy') hg.1 hg.2.2 ha

end KiwiLean.R191
