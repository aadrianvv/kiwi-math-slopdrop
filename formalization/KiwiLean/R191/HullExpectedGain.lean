import KiwiLean.R191.HullBlocks
import KiwiLean.R191.WetPatch
import KiwiLean.R191.VarianceProjection

/-! # Expected volume gain at wet and deep points

Convert the forbidden-cap event to an expected gain by integrating the
hit probability over a positive-mass core of the translated patch. The
deep-point estimate needs only the block miss probability. This bypasses
a conditional decomposition over interacting facets.
-/
set_option autoImplicit false

open MeasureTheory Set Module
open scoped ENNReal

noncomputable section
namespace KiwiLean.R191

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {K : Set E} {x : E} {n : ℕ}

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem clipped_gain_bounds (hvol : μ K = 1) (u : Fin n → E) (x : E) :
    gain (clippedHullVolume μ K) n (x,u) ∈ Icc (0:ℝ) 1 := by
  have hf : μ K ≠ ⊤ := by simp [hvol]
  unfold gain clippedHullVolume
  constructor
  · exact sub_nonneg.mpr (measureReal_mono
      (inter_subset_inter_left K (convexHull_mono (subset_insert _ _)))
      (measure_ne_top_of_subset inter_subset_right hf))
  · exact (sub_le_self _ measureReal_nonneg).trans
      ((measureReal_mono inter_subset_right hf).trans_eq (by simp [Measure.real,hvol]))

theorem integrable_clipped_gain (hK : MeasurableSet K) (hvol : μ K = 1) (n : ℕ) (x : E) :
    Integrable (fun u => gain (clippedHullVolume μ K) n (x,u)) (iid (μ.restrict K) n) := by
  let : IsProbabilityMeasure (μ.restrict K) := ⟨by rw [Measure.restrict_apply_univ,hvol]⟩
  have reg := regular_clippedHullVolume μ hK (show μ K ≠ ⊤ by simp [hvol])
  have hm : Measurable (fun u : Fin n → E => (Fin.cons x u : Fin (n+1) → E)) := by
    refine Measurable.of_eval (fun i => ?_)
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact measurable_const
    | succ i => simp only [Fin.cons_succ]; exact measurable_pi_apply i
  have hi : Measurable (fun u => gain (clippedHullVolume μ K) n (x,u)) := by
    have h₁ : Measurable (fun u : Fin n → E => clippedHullVolume μ K (insert x (range u))) := by
      simpa only [sample,Function.comp_def,Fin.range_cons] using (reg (n+1)).meas.comp hm
    exact h₁.sub (reg n).meas
  apply (integrable_const (1:ℝ)).mono' hi.aestronglyMeasurable
  filter_upwards with u
  rw [Real.norm_eq_abs,abs_of_nonneg (clipped_gain_bounds μ hvol u x).1]
  exact (clipped_gain_bounds μ hvol u x).2

theorem deep_meanGain_bound (hK : IsCompact K) (hvol : μ K = 1) (hx : x ∈ symCore μ K)
    (n : ℕ) :
    meanGain (μ.restrict K) (clippedHullVolume μ K) n x ≤
      (1 - (coreFraction (finrank ℝ E) / 2) ^ (finrank ℝ E + 1)) ^
        (n / (finrank ℝ E + 1)) := by
  let : IsProbabilityMeasure (μ.restrict K) := ⟨by rw [Measure.restrict_apply_univ,hvol]⟩
  refine le_trans ?_ (hullMiss_symCore μ hK hvol hx n)
  have hm := (measurableSet_hullHit x (Fin n)).compl
  rw [← integral_indicator_one hm]
  apply integral_mono (integrable_clipped_gain μ hK.measurableSet hvol n x)
    ((integrable_const (1:ℝ)).indicator hm)
  intro u
  by_cases hu : u ∈ (hullHit x (Fin n))ᶜ
  · rw [indicator_of_mem hu]
    exact (clipped_gain_bounds μ hvol u x).2
  rw [indicator_of_notMem hu]
  have hx' : x ∈ convexHull ℝ (range u) := not_not.mp hu
  have he : convexHull ℝ (insert x (range u)) = convexHull ℝ (range u) :=
    Subset.antisymm (convexHull_min (insert_subset hx' (subset_convexHull ℝ _))
      (convex_convexHull _ _)) (convexHull_mono (subset_insert _ _))
  simp [gain,clippedHullVolume,he]

/-- Fubini conversion of a uniform hit-and-avoidance bound on a set B of test points. -/
theorem patch_meanGain_ge (hK : IsCompact K) (hc : Convex ℝ K) (hvol : μ K = 1)
    (hx : x ∈ K) {A B D : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hBD : B ⊆ D) (hDK : D ⊆ K) {c p : ℝ} (hc' : 0 ≤ c)
    (hgain : ∀ S : Set E, S ⊆ K → Disjoint S A →
        c * μ.real (convexHull ℝ S ∩ D) ≤ μ.real (convexHull ℝ (insert x S) \ convexHull ℝ S))
    (hhit : ∀ y ∈ B, p ≤ (iid (μ.restrict K) n).real
      (hullHit y (Fin n) ∩ univ.pi fun _ => Aᶜ)) :
    c * μ.real B * p ≤ meanGain (μ.restrict K) (clippedHullVolume μ K) n x := by
  let ν := iid (μ.restrict K) n
  let U : Set (Fin n → E) := univ.pi fun _ => Aᶜ
  let S := {z : (Fin n → E) × E | z.2 ∈ convexHull ℝ (range z.1)} ∩ (Prod.fst ⁻¹' U)
  have hU : MeasurableSet U := MeasurableSet.univ_pi fun _ => hA.compl
  have hS : MeasurableSet S :=
    (isClosed_hull_graph (Fin n)).measurableSet.inter (measurable_fst hU)
  let f := S.indicator (1 : (Fin n → E) × E → ℝ)
  let : IsProbabilityMeasure (μ.restrict K) := ⟨by rw [Measure.restrict_apply_univ,hvol]⟩
  have hfin : μ B ≠ ⊤ := measure_ne_top_of_subset (hBD.trans hDK) hK.measure_ne_top
  let : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.mpr hfin
  have hf : Integrable f (ν.prod (μ.restrict B)) := (integrable_const (1:ℝ)).indicator hS
  have hlo : μ.real B * p ≤ ∫ y in B, ∫ u, f (u,y) ∂ν ∂μ := by
    rw [← smul_eq_mul,← setIntegral_const]
    apply setIntegral_mono_on (integrable_const _) hf.integral_prod_right hB
    intro y hy
    refine (hhit y hy).trans_eq ?_
    have he : (fun u => f (u,y)) = (hullHit y (Fin n) ∩ U).indicator (1 : (Fin n → E) → ℝ) :=
      rfl
    rw [he, integral_indicator_one ((measurableSet_hullHit _ _).inter hU)]
  rw [← integral_prod_symm f hf,integral_prod f hf] at hlo
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hlo hc').trans ?_
  rw [← integral_const_mul]
  apply integral_mono_ae (hf.integral_prod_left.const_mul c)
    (integrable_clipped_gain μ hK.measurableSet hvol n x)
  filter_upwards [ae_iid_range_subset (μ := μ) hK.measurableSet n] with u hu
  change c * (∫ y in B, f (u,y) ∂μ) ≤ _
  by_cases h : u ∈ U
  · have he : (fun y => f (u,y)) = (convexHull ℝ (range u)).indicator (1 : E → ℝ) := by
      funext y
      by_cases hy : y ∈ convexHull ℝ (range u) <;> simp [f,S,h,hy]
    have hm := ((finite_range u).isClosed_convexHull ℝ).measurableSet
    rw [he, integral_indicator_one hm, measureReal_restrict_apply hm]
    have hSA : Disjoint (range u) A := Set.disjoint_left.mpr (by
      rintro _ ⟨i,rfl⟩ hi
      exact h i trivial hi)
    have hsub : convexHull ℝ (range u) ⊆ convexHull ℝ (insert x (range u)) :=
      convexHull_mono (subset_insert _ _)
    have hbound := measure_ne_top_of_subset (μ := μ) (convexHull_min (insert_subset hx hu) hc) hK.measure_ne_top
    refine (mul_le_mul_of_nonneg_left (measureReal_mono
      (inter_subset_inter_right _ hBD)
      (measure_ne_top_of_subset (inter_subset_right.trans hDK) hK.measure_ne_top)) hc').trans
        ((hgain _ hu hSA).trans_eq ?_)
    rw [measureReal_sdiff hsub hm hbound, gain, clippedHullVolume_eq μ hc hu,
      clippedHullVolume_eq μ hc (insert_subset hx hu)]
    rfl
  · have hz : (fun y => f (u,y)) = fun _ => 0 := by
      funext y
      simp [f,S,h]
    rw [hz,integral_zero,mul_zero]
    exact (clipped_gain_bounds μ hvol u x).1

end KiwiLean.R191
end

