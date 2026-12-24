import KiwiLean.R404.Dec24ShapeLawCompactness

/-! K1613, §3: every cluster law of literal exact-size laws inherits
deterministic total mass. A compact outer Prokhorov tail bound also
implies compact support almost surely, by the exhaustion of axial balls. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
attribute [local instance] shapeWeakMeasurable shapeWeakBorel

private def massDefect (v : ℝ≥0) : BoundedContinuousFunction (FiniteMeasure (ℝ×ℝ)) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun μ => min 1 |(μ.mass:ℝ)-(v:ℝ)|)
    (continuous_const.min ((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).sub continuous_const).abs)
    1 (fun _ => by rw [Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]; exact min_le_left _ _)

theorem shapeLaw_cluster_mass {P : ℕ→ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))}
    {ν : ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))} (hν : ClusterPt ν (Filter.map P atTop))
    {mass : ℕ→ℝ≥0} {v : ℝ≥0} (hm : Tendsto mass atTop (𝓝 v))
    (actual : ∀ n, ∀ᵐ μ ∂(P n:Measure (FiniteMeasure (ℝ×ℝ))), μ.mass=mass n) :
    ∀ᵐ μ ∂(ν:Measure (FiniteMeasure (ℝ×ℝ))), μ.mass=v := by
  have eq (n : ℕ) : (∫ μ, massDefect v μ ∂(P n:Measure (FiniteMeasure (ℝ×ℝ))))=
      min 1 |(mass n:ℝ)-(v:ℝ)| := by
    apply integral_eq_const
    filter_upwards [actual n] with μ hμ
    change min 1 |(μ.mass:ℝ)-(v:ℝ)|=_
    rw [hμ]
  have cv : Tendsto (fun n => min 1 |(mass n:ℝ)-(v:ℝ)|) atTop (𝓝 0) := by
    have H : Tendsto (fun n => (mass n:ℝ)-(v:ℝ)) atTop (𝓝 ((v:ℝ)-(v:ℝ))) :=
      ((NNReal.continuous_coe.tendsto v).comp hm).sub tendsto_const_nhds
    have J := H.abs
    simpa only [sub_self,abs_zero,min_eq_right zero_le_one] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).min J)
  have H := shapeLaw_cluster_test_limit hν (massDefect v) (cv.congr' (Eventually.of_forall (fun n => (eq n).symm)))
  have nn (μ : FiniteMeasure (ℝ×ℝ)) : 0≤massDefect v μ := le_min zero_le_one (abs_nonneg _)
  have ae := (integral_eq_zero_iff_of_nonneg nn ((massDefect v).integrable _)).mp H
  filter_upwards [ae] with μ hμ
  change min 1 |(μ.mass:ℝ)-(v:ℝ)|=0 at hμ
  have ae0 : |(μ.mass:ℝ)-(v:ℝ)|=0 := by
    by_contra ht
    exact (lt_min zero_lt_one (lt_of_le_of_ne (abs_nonneg _) (Ne.symm ht))).ne' hμ
  exact NNReal.coe_injective (sub_eq_zero.mp (abs_eq_zero.mp ae0))

theorem outerCompact_ae_compact_support {C : ℝ≥0} {u : ℕ→ℝ≥0}
    (hu : Tendsto u atTop (𝓝 0)) {ν : ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))}
    (hν : ν∈shapeOuterCompact C u) :
    ∀ᵐ μ ∂(ν:Measure (FiniteMeasure (ℝ×ℝ))), ∃ k, μ∈shapeCompact C k := by
  let E := (⋃ k : ℕ, shapeCompact C k)ᶜ
  have le (k : ℕ) : ν E≤u k :=
    (ProbabilityMeasure.apply_mono ν (compl_subset_compl.mpr (subset_iUnion (shapeCompact C) k))).trans (hν k)
  have hz : ν E=0 := le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hu le) zero_le
  have H := congrArg (fun x : ℝ≥0 => (x:ℝ≥0∞)) hz
  have z : (ν:Measure (FiniteMeasure (ℝ×ℝ))) E=0 := by simpa only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,ENNReal.coe_zero] using H
  change (ν:Measure (FiniteMeasure (ℝ×ℝ))) {μ | ¬∃ k, μ∈shapeCompact C k}=0
  have eq : {μ | ¬∃ k, μ∈shapeCompact C k}=E := by ext μ; simp [E]
  rw [eq]; exact z

#print axioms shapeLaw_cluster_mass
#print axioms outerCompact_ae_compact_support
end KiwiLean.R404.Triangular
end
