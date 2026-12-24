import KiwiLean.R404.Dec24ShapeNaturalTail
/-! An explicit nonnegative-real envelope for tightness of a sequence of
probability laws; k=0,1 use only the probability bound. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
def compactEnvelope (C γ:ℝ)(k:ℕ):ℝ≥0 :=
  if k<2 then 1 else Real.toNNReal (C * Real.exp (-(γ*(k:ℝ))))
theorem compactEnvelope_tendsto (C:ℝ){γ:ℝ}(gp:0<γ):
    Tendsto (compactEnvelope C γ) atTop (𝓝 0):=by
  have hz:Tendsto (fun k:ℕ=>Real.exp (-(γ*(k:ℝ)))) atTop (𝓝 0):=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop gp)
  have hc:Tendsto (fun k:ℕ=>C*Real.exp (-(γ*(k:ℝ)))) atTop (𝓝 0):=by
    simpa only [mul_zero] using hz.const_mul C
  have hn := (continuous_real_toNNReal.tendsto 0).comp hc
  have he:(fun k:ℕ=>Real.toNNReal (C*Real.exp (-(γ*(k:ℝ)))))=ᶠ[atTop] compactEnvelope C γ:=by
    filter_upwards [eventually_ge_atTop 2] with k hk
    simp [compactEnvelope,not_lt.mpr hk]
  simpa only [Real.toNNReal_zero] using (hn.congr' he)
theorem bound_by_source {X:Type*} [MeasurableSpace X] (ν:ProbabilityMeasure X)(S:Set X)
    (p:Set.Icc (0:ℝ) 1)(n:ℕ)(pos:0<fullVolumeMass p n)(x z:ℝ)
    (inc:(ν:Measure X) S≤(exactShapeSource p n pos:Measure Config) {ω|ENNReal.ofReal x≤clusterRadius ω})
    (rr:conditionedRadius p n x≤z):ν S≤Real.toNNReal z:=by
  apply ENNReal.coe_le_coe.mp
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  apply inc.trans
  rw [←ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal rr
#print axioms compactEnvelope_tendsto
#print axioms bound_by_source
end KiwiLean.R404.Triangular.Shape
