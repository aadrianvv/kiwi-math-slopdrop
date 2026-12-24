import KiwiLean.R404.Dec24ShapeLiteralCenteredEmpirical
import KiwiLean.R404.Dec24ShapeGyrationMomentEndpoint
import KiwiLean.R404.TriangularShell
/-! On every literal nonempty n-site cluster the gyration variable is
the usual physical root-mean squared pair-distance (with the factor
1/2), divided by n^(1/d). No appeal to support tails in the probability
law is needed for this deterministic identity. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Topology BigOperators Classical
attribute [local instance] shapeWeakMeasurable shapeWeakBorel
theorem finite_empirical_good {n:ℕ}(hn:0<n){ω:Config}(h:clusterVolume ω=(n:ℕ∞)):
    ∃k:ℕ,exactShapeEmpirical (shapeNaturalScale n) ω∈shapeGood k:=by
  have fr:clusterRadius ω≠⊤:=(finite_radius_iff_finite_volume ω).mpr (by rw [h];exact ENat.natCast_ne_top _)
  let R:=shapeNaturalScale n
  have rp:0<R:=shapeNaturalScale_pos hn
  obtain ⟨k,hk⟩:=exists_nat_ge (2*(clusterRadius ω).toReal/R)
  refine ⟨k,actualShapeGood_of_radius hn h k ?_⟩
  rw [←ENNReal.ofReal_toReal fr]
  apply ENNReal.ofReal_le_ofReal
  have H:2*(clusterRadius ω).toReal≤(k:ℝ)*R:=(div_le_iff₀ rp).mp hk
  change _≤(k:ℝ)/2*R
  linarith
theorem empirical_gyration_pair_sum {n:ℕ}(hn:0<n){ω:Config}(h:clusterVolume ω=(n:ℕ∞)):
    let R:=shapeNaturalScale n
    let C:=finiteShapeSites ω
    (shapeGyration (exactShapeEmpirical R ω))^2=
      (n:ℝ)⁻¹*(∑s∈C,(n:ℝ)⁻¹*∑t∈C,dist (R⁻¹ • equilateral s) (R⁻¹ • equilateral t)^2)/2:=by
  intro R C
  let μ:=exactShapeEmpirical R ω
  obtain ⟨k,hk⟩:=finite_empirical_good hn h
  have ks:μ∈shapeGood k:=hk
  let f (z:(ℝ×ℝ)×(ℝ×ℝ)):=dist (shapePhysicalChart z.1) (shapePhysicalChart z.2)^2
  have meas:Measurable f:=((continuous_shapePhysicalChart.comp continuous_fst).dist
    (continuous_shapePhysicalChart.comp continuous_snd)).pow 2 |>.measurable
  have pairs:∀ᵐ z ∂((μ:Measure (ℝ×ℝ)).prod (μ:Measure (ℝ×ℝ))),
      ‖shapePhysicalChart z.1‖≤(k:ℝ) ∧ ‖shapePhysicalChart z.2‖≤(k:ℝ):=by
    apply (Measure.ae_prod_iff_ae_ae _).mpr
    · exact ks.2.mono fun _ hx=>ks.2.mono fun _ hy=>⟨hx,hy⟩
    · exact (measurableSet_le (continuous_shapePhysicalChart.comp continuous_fst).norm.measurable measurable_const).inter
        (measurableSet_le (continuous_shapePhysicalChart.comp continuous_snd).norm.measurable measurable_const)
  have it:Integrable f ((μ:Measure (ℝ×ℝ)).prod (μ:Measure (ℝ×ℝ))):=by
    apply Integrable.of_bound meas.aestronglyMeasurable (4*(k:ℝ)^2)
    filter_upwards [pairs] with z hz
    have H:dist (shapePhysicalChart z.1) (shapePhysicalChart z.2)≤2*(k:ℝ):=by
      rw [dist_eq_norm];linarith [norm_sub_le (shapePhysicalChart z.1) (shapePhysicalChart z.2),hz.1,hz.2]
    change ‖dist (shapePhysicalChart z.1) (shapePhysicalChart z.2)^2‖≤_
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [(sq_le_sq₀ dist_nonneg (show 0≤2*(k:ℝ) by positivity)).mpr H]
  have nn:0≤shapeGyrationObservable μ:=by rw [shapeGyrationObservable_eq_pair ks];unfold KiwiLean.R404.Shape.pairGyrationSq;positivity
  rw [shapeGyration,Real.sq_sqrt nn,shapeGyrationObservable_eq_pair ks]
  unfold KiwiLean.R404.Shape.pairGyrationSq
  change (∫z,f z ∂((μ:Measure (ℝ×ℝ)).prod (μ:Measure (ℝ×ℝ))))/2=_
  rw [integral_prod f it]
  congr 1
  rw [literal_site_average hn ω (fun x=>∫y,f (x,y) ∂(μ:Measure (ℝ×ℝ)))]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [literal_site_average hn ω (fun y=>f (RecordCross.areaPoint R s,y))]
  simp only [f,shapePhysicalChart_areaPoint]
  rfl
#print axioms empirical_gyration_pair_sum
end KiwiLean.R404.Triangular.Shape
