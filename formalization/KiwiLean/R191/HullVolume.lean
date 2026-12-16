import KiwiLean.R191.EfronStein
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # R191 §5: the volume statistic of the iid random hull

The incidence graph of a finite hull is closed: a point outside it can
be strictly separated by a continuous linear functional, and all the
strict inequalities persist locally. Integrating a section of this graph
proves measurability. Intersecting with the fixed container gives a global
bound on the statistic, then the intersection disappears almost surely.
-/
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section
namespace KiwiLean.R191

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint closedness in the sample and the tested point, including
the empty sample and repeated or affinely dependent entries. -/
theorem isClosed_hull_graph (ι : Type*) [Finite ι] :
    IsClosed {z : (ι → E) × E | z.2 ∈ convexHull ℝ (range z.1)} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro z hz
  obtain ⟨l, a, hl, ha⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (range z.1)) ((finite_range z.1).isClosed_convexHull ℝ)
    (show z.2 ∉ convexHull ℝ (range z.1) from hz)
  let U := {w : (ι → E) × E | ∀ i, l (w.1 i) < a}
  let V := {w : (ι → E) × E | a < l w.2}
  have ho : IsOpen U := by
    unfold U
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt
      (l.continuous.comp ((continuous_apply i).comp continuous_fst)) continuous_const
  refine ⟨U ∩ V, ?_, ho.inter (isOpen_lt continuous_const (l.continuous.comp continuous_snd)),
    fun i => hl _ (subset_convexHull ℝ _ (mem_range_self i)), ha⟩
  intro w hw hw'
  have hin : range w.1 ⊆ {x | l x ≤ a} := by
    rintro _ ⟨i, rfl⟩
    exact (hw.1 i).le
  exact (show a < l w.2 from hw.2).not_ge ((convexHull_min hin (convex_halfSpace_le l.toLinearMap.isLinear a)) hw')

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def hullVolume (μ : Measure E) (S : Set E) : ℝ := μ.real (convexHull ℝ S)

def clippedHullVolume (μ : Measure E) (K S : Set E) : ℝ := μ.real (convexHull ℝ S ∩ K)

theorem measurable_hullVolume (μ : Measure E) [SFinite μ] (n : ℕ) :
    Measurable (sample (hullVolume μ) n) :=
  (measurable_measure_prodMk_left (ν := μ)
    (isClosed_hull_graph (E := E) (Fin n)).measurableSet).ennreal_toReal

theorem regular_clippedHullVolume (μ : Measure E) [SFinite μ] {K : Set E}
    (hK : MeasurableSet K) (hfin : μ K ≠ ⊤) (n : ℕ) : Regular (clippedHullVolume μ K) n := by
  constructor
  · have hm := (isClosed_hull_graph (E := E) (Fin n)).measurableSet.inter
      (measurable_snd hK)
    exact (measurable_measure_prodMk_left (ν := μ) hm).ennreal_toReal
  · refine ⟨μ.real K, fun u => ?_⟩
    rw [sample, clippedHullVolume, Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_mono inter_subset_right hfin

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem ae_iid_range_subset {μ : Measure E} {K : Set E} [IsFiniteMeasure (μ.restrict K)]
    (hK : MeasurableSet K) (n : ℕ) : ∀ᵐ u ∂iid (μ.restrict K) n, range u ⊆ K := by
  have hall : ∀ᵐ u ∂iid (μ.restrict K) n, ∀ i, u i ∈ K :=
    ae_all_iff.mpr fun i => (Measure.tendsto_eval_ae_ae
      (μ := fun _ : Fin n => μ.restrict K) (i := i)).eventually (ae_restrict_mem hK)
  filter_upwards [hall] with u hu
  exact range_subset_iff.mpr hu

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem clippedHullVolume_eq (μ : Measure E) {S K : Set E} (hc : Convex ℝ K) (hs : S ⊆ K) :
    clippedHullVolume μ K S = hullVolume μ S := by
  rw [clippedHullVolume, inter_eq_left.mpr (convexHull_min hs hc), hullVolume]

/-- The deletion inequality for the actual ambient volume of the
convex hull of independent uniform samples, without a bounded or
measurable-statistic hypothesis. -/
theorem variance_hullVolume_le_gain (μ : Measure E) [SFinite μ] {K : Set E}
    (hK : MeasurableSet K) (hc : Convex ℝ K) [IsProbabilityMeasure (μ.restrict K)] (n : ℕ) :
    variance (sample (hullVolume μ) (n+1)) (iid (μ.restrict K) (n+1)) ≤
      ((n : ℝ)+1) * ∫ z, gain (hullVolume μ) n z ^ 2
        ∂(μ.restrict K).prod (iid (μ.restrict K) n) := by
  have hfin : μ K ≠ ⊤ := by
    rw [← Measure.restrict_apply_univ]
    exact measure_ne_top _ _
  have reg := regular_clippedHullVolume μ hK hfin
  have hs : sample (hullVolume μ) (n+1) =ᵐ[iid (μ.restrict K) (n+1)]
      sample (clippedHullVolume μ K) (n+1) := by
    filter_upwards [ae_iid_range_subset hK (n+1)] with u hu
    exact (clippedHullVolume_eq μ hc hu).symm
  have hg : (fun z => gain (hullVolume μ) n z ^ 2)
      =ᵐ[(μ.restrict K).prod (iid (μ.restrict K) n)]
      (fun z => gain (clippedHullVolume μ K) n z ^ 2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hK),
      Measure.quasiMeasurePreserving_snd.ae (ae_iid_range_subset hK n)] with z hx hu
    rw [gain, gain, clippedHullVolume_eq μ hc hu,
      clippedHullVolume_eq μ hc (insert_subset hx hu)]
  rw [variance_congr hs, integral_congr_ae hg]
  exact efronStein (μ.restrict K) (reg _) (reg _)

end KiwiLean.R191
end
