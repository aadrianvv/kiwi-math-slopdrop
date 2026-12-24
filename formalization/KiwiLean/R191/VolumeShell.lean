import KiwiLean.R191.VolumeCover
import KiwiLean.R191.HullVolume
import KiwiLean.R191.FacetPosition
import KiwiLean.R191.VisibleShells
import KiwiLean.R191.FacetOrientation

/-! # R191 §5: charging actual hull-volume gain to dyadic facet mass

A separating facet from `VolumeCover` can depend on the particular point
being covered. To get a finite union, fix *one* oriented cut per visible
label set. Affine spanning of these labels together with the viewer
forces that cut to have the same strict exterior side as the separating
one. The resulting cover is charged once per facet, not once per point.
-/
set_option autoImplicit false

open MeasureTheory Module
open scoped Classical ENNReal

noncomputable section
namespace KiwiLean.R191

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {K : Set E} {z : E × (Fin n → E)}

/-- Translate the tight physical sample points to a defining label set. -/
private theorem gained_point_cut (hinj : Function.Injective z.2)
    (hg : SampleGeneralPosition (Finset.univ.image z.2)) (hn : finrank ℝ E + 1 ≤ n)
    {w : E} (hw : w ∈ convexHull ℝ (insert z.1 (Set.range z.2)) \
      convexHull ℝ (Set.range z.2)) :
    ∃ I : Finset (Fin n), I.card = finrank ℝ E ∧
      ∃ q : CutParams E, q.2 < q.1 z.1 ∧ (∀ i, q.1 (z.2 i) ≤ q.2) ∧
        (∀ i ∈ I, q.2 = q.1 (z.2 i)) ∧ q.2 < q.1 w := by
  let S := Finset.univ.image z.2
  have he : (↑S : Set E) = Set.range z.2 := by simp [S]
  have hs : finrank ℝ E + 1 ≤ S.card := by
    rwa [show S.card = n by simp [S, Finset.card_image_of_injective _ hinj]]
  rw [← he] at hw
  obtain ⟨F,hF,hc,u,hu,hx,hw'⟩ := gained_point_separated hg hs hw
  obtain ⟨I, rfl⟩ := Finset.subset_univ_image_iff.mp hF
  rw [Finset.card_image_of_injective _ hinj] at hc
  let q : CutParams E := (u.linear.toContinuousLinearMap, -u 0)
  have heq (v : E) : q.1 v - q.2 = u v := by
    change u.linear v - -u 0 = u v
    rw [sub_neg_eq_add]
    exact (congrFun u.decomp v).symm
  have hy (i : Fin n) : z.2 i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨I,hc,q,sub_pos.mp ((heq _).symm ▸ hx),?_,?_,sub_pos.mp ((heq _).symm ▸ hw')⟩
  · intro i
    rw [← sub_nonpos, heq]
    exact hu.1 _ (hy i)
  · intro i hi
    rw [eq_comm, ← sub_eq_zero, heq]
    exact (hu.2 _ (hy i)).mpr (Finset.mem_image_of_mem _ hi)

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Deterministic volume of the gained region, bounded using one cap per
visible facet and every shell in the finite dyadic partition. -/
theorem gained_volume_le_shellMass (hc : Convex ℝ K) (hvol : μ K = 1)
    (hn : finrank ℝ E + 1 ≤ n) (hx : z.1 ∈ K) (hy : ∀ i, z.2 i ∈ K)
    (hinj : Function.Injective z.2) (hg : SampleGeneralPosition (Finset.univ.image z.2))
    (ha : ∀ I : Finset (Fin n), I.card = finrank ℝ E → AffineIndependent ℝ (facetTuple I z)) :
    μ.real (convexHull ℝ (insert z.1 (Set.range z.2)) \ convexHull ℝ (Set.range z.2)) ≤
      1/n * shellMass μ K (finrank ℝ E) z := by
  let V := (Finset.univ.powersetCard (finrank ℝ E)).filter (visibleAt z)
  have hsize (I) (hI : I ∈ V) : I.card = finrank ℝ E :=
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2
  have hcut : ∀ I ∈ V, ∃ p : CutParams E, p.2 < p.1 z.1 ∧ (∀ i, p.1 (z.2 i) ≤ p.2) ∧
      ∀ i ∈ I, p.2 = p.1 (z.2 i) := fun _ hI => (Finset.mem_filter.mp hI).2
  choose! p hp using hcut
  refine covered_volume_le_shellMass μ hvol (by omega) hx hy hsize
    (fun I hI => ha I (hsize I hI)) p hp ?_
  intro w hw
  obtain ⟨I,hI,q,hqx,hqs,hqt,hqw⟩ := gained_point_cut hinj hg hn hw
  have hmem : I ∈ V := Finset.mem_filter.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I,hI⟩, q,hqx,hqs,hqt⟩
  obtain ⟨hpx,_,hpt⟩ := hp I hmem
  have hspan := facetTuple_spans hI (ha I hI)
  have hpw := (strictCut_iff_of_spanning (p := q) (p' := p I) hspan hqt hpt hqx hpx w).mp hqw
  have hin : insert z.1 (Set.range z.2) ⊆ K :=
    Set.insert_subset hx (Set.range_subset_iff.mpr hy)
  exact Set.mem_iUnion.mpr ⟨I,Set.mem_iUnion.mpr ⟨hmem,convexHull_min hin hc hw.1,hpw.le⟩⟩

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem abs_gain_clippedHullVolume (hc : Convex ℝ K) (hfin : μ K ≠ ⊤)
    (hx : z.1 ∈ K) (hy : Set.range z.2 ⊆ K) :
    |gain (clippedHullVolume μ K) n z| =
      μ.real (convexHull ℝ (insert z.1 (Set.range z.2)) \ convexHull ℝ (Set.range z.2)) := by
  have hsub : convexHull ℝ (Set.range z.2) ⊆ convexHull ℝ (insert z.1 (Set.range z.2)) :=
    convexHull_mono (Set.subset_insert _ _)
  have hbound := measure_ne_top_of_subset (convexHull_min (Set.insert_subset hx hy) hc) hfin
  rw [gain, clippedHullVolume_eq μ hc hy, clippedHullVolume_eq μ hc (Set.insert_subset hx hy),
    hullVolume, hullVolume, abs_of_nonneg (sub_nonneg.mpr (measureReal_mono hsub hbound)),
    measureReal_sdiff hsub ((Set.finite_range z.2).isClosed_convexHull ℝ).measurableSet hbound]

/-- The actual add-one bound, including all geometric and almost-sure
inputs to the volume instance of (9). -/
theorem ae_clippedHullVolume_shell (hK : MeasurableSet K) (hc : Convex ℝ K) (hvol : μ K = 1)
    (hd : 1 ≤ finrank ℝ E) (hn : finrank ℝ E + 1 ≤ n) :
    ∀ᵐ z ∂(μ.restrict K).prod (iid (μ.restrict K) n),
      |gain (clippedHullVolume μ K) n z| ≤ (1 : ℝ)/n * shellMass μ K (finrank ℝ E) z := by
  let : IsProbabilityMeasure (μ.restrict K) := ⟨by rw [Measure.restrict_apply_univ, hvol]⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hK),
    Measure.quasiMeasurePreserving_snd.ae (ae_iid_range_subset hK n),
    Measure.quasiMeasurePreserving_snd.ae (ae_iid_injective μ K hd n),
    Measure.quasiMeasurePreserving_snd.ae (ae_sampleGeneralPosition μ K hd n),
    ae_facetTuple_independent μ K n] with z hx hy hinj hg ha
  rw [abs_gain_clippedHullVolume μ hc (by simp [hvol]) hx hy]
  exact gained_volume_le_shellMass μ hc hvol hn hx (Set.range_subset_iff.mp hy) hinj hg ha

end KiwiLean.R191
end
