import KiwiLean.R404.Dec24ShapeGyrationMomentEndpoint

/-! K1613, §5. A compactly supported nonatomic mass-one limit has
strictly positive physical gyration, and its mean and RMS are strictly
positive whenever the moments are integrable. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory
open scoped ENNReal Topology
attribute [local instance] shapeWeakMeasurable shapeWeakBorel

theorem shapeGyration_pos_of_nonatomic {μ : FiniteMeasure (ℝ×ℝ)} {k : ℕ}
    (h : μ∈shapeGood k) (hn : ∀ u, (μ:Measure (ℝ×ℝ)) {u}=0) : 0<shapeGyration μ := by
  let ν : Measure (ℝ×ℝ) := μ
  let : IsProbabilityMeasure ν := ⟨by change (μ:Measure (ℝ×ℝ)) univ=1; rw [←FiniteMeasure.ennreal_mass,h.1,ENNReal.coe_one]⟩
  let : NullSingletonClass ν := ⟨hn⟩
  have hf := continuous_shapePhysicalChart.measurable
  have mp : MeasurableSet {z : (ℝ×ℝ)×(ℝ×ℝ) | ‖shapePhysicalChart z.1‖≤(k:ℝ) ∧ ‖shapePhysicalChart z.2‖≤(k:ℝ)} :=
    (measurableSet_le (hf.comp measurable_fst).norm measurable_const).inter
      (measurableSet_le (hf.comp measurable_snd).norm measurable_const)
  have pair : ∀ᵐ z ∂(ν.prod ν), ‖shapePhysicalChart z.1‖≤(k:ℝ) ∧ ‖shapePhysicalChart z.2‖≤(k:ℝ) :=
    (Measure.ae_prod_iff_ae_ae mp).mpr (h.2.mono fun x hx => h.2.mono fun y hy => ⟨hx,hy⟩)
  have gi : Integrable (fun z : (ℝ×ℝ)×(ℝ×ℝ) => dist (shapePhysicalChart z.1) (shapePhysicalChart z.2)^2) (ν.prod ν) := by
    apply Integrable.of_bound (((hf.comp measurable_fst).dist (hf.comp measurable_snd)).pow_const 2).aestronglyMeasurable (4*(k:ℝ)^2)
    filter_upwards [pair] with z hz
    have H : dist (shapePhysicalChart z.1) (shapePhysicalChart z.2)≤2*(k:ℝ) := by
      rw [dist_eq_norm]
      linarith [norm_sub_le (shapePhysicalChart z.1) (shapePhysicalChart z.2),hz.1,hz.2]
    change ‖dist (shapePhysicalChart z.1) (shapePhysicalChart z.2)^2‖≤4*(k:ℝ)^2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [(sq_le_sq₀ dist_nonneg (show 0≤2*(k:ℝ) by positivity)).mpr H]
  rw [shapeGyration,shapeGyrationObservable_eq_pair h]
  exact Real.sqrt_pos.mpr (Shape.pairGyrationSq_pos ν shapePhysicalChart injective_shapePhysicalChart gi)

theorem shapeGyration_mean_rms_positive (ν : ProbabilityMeasure (FiniteMeasure (ℝ×ℝ)))
    (h : ∀ᵐ μ ∂(ν:Measure (FiniteMeasure (ℝ×ℝ))), (∃ k, μ∈shapeGood k) ∧
      ∀ u, (μ:Measure (ℝ×ℝ)) {u}=0)
    (hi : Integrable shapeGyration (ν:Measure (FiniteMeasure (ℝ×ℝ))))
    (h2 : Integrable (fun μ => (shapeGyration μ)^2) (ν:Measure (FiniteMeasure (ℝ×ℝ)))) :
    0<(∫ μ, shapeGyration μ ∂(ν:Measure (FiniteMeasure (ℝ×ℝ)))) ∧
      0<Real.sqrt (∫ μ, (shapeGyration μ)^2 ∂(ν:Measure (FiniteMeasure (ℝ×ℝ)))) := by
  have hp : ∀ᵐ μ ∂(ν:Measure (FiniteMeasure (ℝ×ℝ))), 0<shapeGyration μ :=
    h.mono fun μ hs => by obtain ⟨⟨k,hk⟩,hn⟩ := hs; exact shapeGyration_pos_of_nonatomic hk hn
  have e1 : ∀ᵐ μ ∂(ν:Measure (FiniteMeasure (ℝ×ℝ))), μ∈Function.support shapeGyration :=
    hp.mono fun μ hm => hm.ne'
  have e2 : ∀ᵐ μ ∂(ν:Measure (FiniteMeasure (ℝ×ℝ))), μ∈Function.support (fun μ => (shapeGyration μ)^2) :=
    hp.mono fun μ hm => pow_ne_zero _ hm.ne'
  constructor
  · apply (integral_pos_iff_support_of_nonneg shapeGyration_nonneg hi).mpr
    change 0<(ν:Measure (FiniteMeasure (ℝ×ℝ))) {μ | μ∈Function.support shapeGyration}
    rw [measure_congr (ae_eq_univ.mpr e1),measure_univ]
    exact zero_lt_one
  · apply Real.sqrt_pos.mpr
    apply (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) h2).mpr
    change 0<(ν:Measure (FiniteMeasure (ℝ×ℝ))) {μ | μ∈Function.support (fun μ => (shapeGyration μ)^2)}
    rw [measure_congr (ae_eq_univ.mpr e2),measure_univ]
    exact zero_lt_one

#print axioms shapeGyration_mean_rms_positive
end KiwiLean.R404.Triangular
end
