import KiwiLean.R191.TupleBarycenter
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Maps.Proper.Basic

/-!
# R191 §§2–3: closedness of the common-cap relation

Normalize a cutting functional and its offset *together*. This compactifies
the witnesses without a bound on the diameter of the container. Every such
nonzero pair has a null boundary, including the constant cuts. Inner regularity
and the tube lemma give the needed lower semicontinuity of cap volume. We
project out only a compact set of witnesses.
-/

set_option autoImplicit false

open MeasureTheory Set Metric
open scoped ENNReal

namespace KiwiLean.R191

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint parameter for a cutting functional and its offset. -/
abbrev CutParams (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (E →L[ℝ] ℝ) × ℝ

/-- Every weak half-space admits a jointly normalized presentation. The
zero pair, defining the whole space, can be replaced by (0,-1). -/
theorem exists_normalized_cut (p : CutParams E) :
    ∃ r : CutParams E, r ∈ sphere 0 1 ∧ ∀ z, r.2 ≤ r.1 z ↔ p.2 ≤ p.1 z := by
  by_cases hp : p = 0
  · subst p
    refine ⟨(0,-1), ?_, ?_⟩
    · simp [Prod.norm_def]
    · intro z
      simp
  have hn := norm_pos_iff.mpr hp
  refine ⟨‖p‖⁻¹ • p, mem_sphere_zero_iff_norm.mpr ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  · intro z
    change ‖p‖⁻¹ * p.2 ≤ ‖p‖⁻¹ * p.1 z ↔ _
    exact mul_le_mul_iff_right₀ (inv_pos.mpr hn)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

/-- If the level set is nonempty, its translate is a proper kernel.
In particular open and closed versions of a nonzero cut have equal volume. -/
theorem measure_cut_boundary_zero {p : CutParams E} (hp : p ≠ 0) :
    μ {z | p.2 = p.1 z} = 0 := by
  by_cases he : ∃ z, p.2 = p.1 z
  · obtain ⟨w, hw⟩ := he
    have hk : LinearMap.ker p.1.toLinearMap ≠ ⊤ := by
      intro hk
      have hzero : p.1 = 0 := ContinuousLinearMap.coe_injective (LinearMap.ker_eq_top.mp hk)
      apply hp
      exact Prod.ext hzero (by simpa [hzero] using hw)
    have hsub : {z | p.2 = p.1 z} ⊆
        (fun z => z + -w) ⁻¹' (LinearMap.ker p.1.toLinearMap : Set E) := by
      intro z hz
      change p.2 = p.1 z at hz
      change p.1 (z + -w) = 0
      rw [map_add, map_neg, ← hw, ← hz, add_neg_cancel]
    refine measure_mono_null hsub ?_
    rw [measure_preimage_add_right, Measure.addHaar_submodule _ _ hk]
  · have hempty : {z | p.2 = p.1 z} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun z h => he ⟨z,h⟩
    rw [hempty, measure_empty]

theorem measure_cut_eq_strict (K : Set E) {p : CutParams E} (hp : p ≠ 0) :
    μ {z | z ∈ K ∧ p.2 ≤ p.1 z} = μ {z | z ∈ K ∧ p.2 < p.1 z} := by
  apply le_antisymm
  · have h : {z | z ∈ K ∧ p.2 ≤ p.1 z} ⊆
        {z | z ∈ K ∧ p.2 < p.1 z} ∪ {z | p.2 = p.1 z} := by
      rintro z ⟨hz, h⟩
      rcases h.lt_or_eq with h|h
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr h
    exact (measure_mono h).trans ((measure_union_le _ _).trans_eq
      (by rw [measure_cut_boundary_zero μ hp, add_zero]))
  · exact measure_mono fun _ h => ⟨h.1, h.2.le⟩

/-- A compact subset of a strict cap stays in that cap under a small
perturbation of both parameters. -/
theorem isClosed_strictCut_sublevel {K : Set E} (hK : MeasurableSet K) (t : ℝ≥0∞) :
    IsClosed {p : CutParams E | μ {z | z ∈ K ∧ p.2 < p.1 z} ≤ t} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro p hp
  have hbig : t < μ {z | z ∈ K ∧ p.2 < p.1 z} := lt_of_not_ge hp
  have hmeas : MeasurableSet {z | z ∈ K ∧ p.2 < p.1 z} :=
    hK.inter (isOpen_lt continuous_const p.1.continuous).measurableSet
  obtain ⟨S,hsub,hS,ht⟩ := hmeas.exists_lt_isCompact hbig
  have hU : IsOpen {v : CutParams E × E | v.1.2 < v.1.1 v.2} :=
    isOpen_lt continuous_fst.snd (continuous_fst.fst.clm_apply continuous_snd)
  have hcov : {p} ×ˢ S ⊆ {v : CutParams E × E | v.1.2 < v.1.1 v.2} := by
    rintro ⟨q,z⟩ ⟨hq,hz⟩
    obtain rfl : q = p := hq
    exact (hsub hz).2
  obtain ⟨U, V, hu, _, hpu, hsv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hS hU hcov
  refine ⟨U, ?_, hu, hpu rfl⟩
  intro q hq hle
  have hsub' : S ⊆ {z | z ∈ K ∧ q.2 < q.1 z} :=
    fun z hz => ⟨(hsub hz).1, huv (show (q,z) ∈ U ×ˢ V from ⟨hq,hsv hz⟩)⟩
  exact (ht.trans_le (measure_mono hsub')).not_ge hle

/-- The witness set for the common-cap relation. -/
def normalizedCuts (K : Set E) (t : ℝ≥0∞) : Set (CutParams E) :=
  sphere 0 1 ∩ {p | μ {z | z ∈ K ∧ p.2 < p.1 z} ≤ t}

theorem isCompact_normalizedCuts {K : Set E} (hK : MeasurableSet K) (t : ℝ≥0∞) :
    IsCompact (normalizedCuts μ K t) :=
  (isCompact_sphere _ _).inter_right (isClosed_strictCut_sublevel μ hK t)

theorem mem_smallCaps_iff_normalized {K C : Set E} {t : ℝ≥0∞} :
    C ∈ smallCaps μ K t ↔
      ∃ p ∈ normalizedCuts μ K t, C = {z | z ∈ K ∧ p.2 ≤ p.1 z} := by
  constructor
  · rintro ⟨hvol,l,a,rfl⟩
    obtain ⟨p,hp,he⟩ := exists_normalized_cut (l,a)
    have heq : {z | z ∈ K ∧ a ≤ l z} = {z | z ∈ K ∧ p.2 ≤ p.1 z} := by
      ext z
      simp [he]
    rw [heq] at hvol
    have hs : {z | z ∈ K ∧ p.2 < p.1 z} ⊆ {z | z ∈ K ∧ p.2 ≤ p.1 z} :=
      fun _ hz => ⟨hz.1,hz.2.le⟩
    exact ⟨p, ⟨hp, (measure_mono hs).trans hvol⟩, heq⟩
  · rintro ⟨p, ⟨hp, hvol⟩, rfl⟩
    have hn : p ≠ 0 := by
      intro eq
      simpa [eq] using (mem_sphere_zero_iff_norm.mp hp)
    refine ⟨?_, p.1, p.2, rfl⟩
    rw [measure_cut_eq_strict μ K hn]
    exact hvol

/-- An arbitrary family of continuous point observations is coverable by
one small cap on a closed set of parameters, even for an infinite family. -/
theorem isClosed_commonCap {K : Set E} (hK : IsClosed K) (t : ℝ≥0∞)
    {X ι : Type*} [TopologicalSpace X] (f : ι → X → E) (hf : ∀ i, Continuous (f i)) :
    IsClosed {x | ∃ C ∈ smallCaps μ K t, ∀ i, f i x ∈ C} := by
  let S := normalizedCuts μ K t
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_normalizedCuts μ hK.measurableSet t)
  let A := {v : X × S | ∀ i, f i v.1 ∈ K ∧ v.2.val.2 ≤ v.2.val.1 (f i v.1)}
  have hA : IsClosed A := by
    unfold A
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun i => ?_
    have hp : Continuous fun v : X × S => v.2.val := continuous_snd.subtype_val
    have hfi : Continuous fun v : X × S => f i v.1 := (hf i).comp continuous_fst
    exact (hK.preimage hfi).inter (isClosed_le hp.snd (hp.fst.clm_apply hfi))
  have eq : {x | ∃ C ∈ smallCaps μ K t, ∀ i, f i x ∈ C} = Prod.fst '' A := by
    ext x
    constructor
    · rintro ⟨C,hC,hx⟩
      obtain ⟨p,hp,rfl⟩ := (mem_smallCaps_iff_normalized μ).mp hC
      exact ⟨(x,⟨p,hp⟩), hx, rfl⟩
    · rintro ⟨⟨x,p⟩,hx,rfl⟩
      exact ⟨_, (mem_smallCaps_iff_normalized μ).mpr ⟨p.val,p.property,rfl⟩, hx⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ hA


theorem isClosed_capTuples_graph {K : Set E} (hK : IsClosed K) (t : ℝ≥0∞) (q : ℕ) :
    IsClosed {p : E × (Fin q → E) | p.2 ∈ capTuples μ K t q p.1} := by
  let f : Option (Fin q) → (E × (Fin q → E)) → E := fun i p => i.elim p.1 p.2
  have hf : ∀ i, Continuous (f i) := by
    rintro (_|i)
    · exact continuous_fst
    · exact (continuous_apply i).comp continuous_snd
  simpa [f, capTuples, Option.forall] using isClosed_commonCap μ hK t f hf

theorem isClosed_capTuples {K : Set E} (hK : IsClosed K) (t : ℝ≥0∞) (q : ℕ) (x : E) :
    IsClosed (capTuples μ K t q x) :=
  (isClosed_capTuples_graph μ hK t q).preimage
    (show Continuous (Prod.mk x : (Fin q → E) → _) from continuous_const.prodMk continuous_id)

theorem isClosed_capPartners_graph {K : Set E} (hK : IsClosed K) (t : ℝ≥0∞) :
    IsClosed {p : E × E | p.2 ∈ capPartners μ K t p.1} := by
  let f : E × E → E × (Fin 1 → E) := fun p => (p.1, fun _ => p.2)
  have he : {p : E × E | p.2 ∈ capPartners μ K t p.1} =
      f ⁻¹' {p : E × (Fin 1 → E) | p.2 ∈ capTuples μ K t 1 p.1} := by
    ext p
    simp [f, capTuples, capPartners]
  rw [he]
  exact (isClosed_capTuples_graph μ hK t 1).preimage (by unfold f; fun_prop)

theorem isClosed_capPartners {K : Set E} (hK : IsClosed K) (t : ℝ≥0∞) (x : E) :
    IsClosed (capPartners μ K t x) :=
  (isClosed_capPartners_graph μ hK t).preimage
    (show Continuous (Prod.mk x : E → _) from continuous_const.prodMk continuous_id)

/-- Measurability of Vₜ, including when K has empty interior. -/
theorem measurable_capPartners_volume {K : Set E} (hK : IsClosed K) (t : ℝ≥0∞) :
    Measurable fun x => μ (capPartners μ K t x) :=
  measurable_measure_prodMk_left (isClosed_capPartners_graph μ hK t).measurableSet

theorem measurable_capTuples_volume {K : Set E} (hK : IsClosed K) (t : ℝ≥0∞) (q : ℕ) :
    Measurable fun x => Measure.pi (fun _ : Fin q => μ.restrict K) (capTuples μ K t q x) :=
  measurable_measure_prodMk_left (isClosed_capTuples_graph μ hK t q).measurableSet

end KiwiLean.R191
