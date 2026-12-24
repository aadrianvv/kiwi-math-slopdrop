import KiwiLean.R404.Dec24ShapeWeakLawSupport
import KiwiLean.R404.Dec24ShapeGyrationRadius
import KiwiLean.R404.Dec24ShapeAllMomentConvergence

/-! K1613, §5. From weak convergence of the actual exact-mass spatial
laws and uniform exponential tails for their enclosing radius, obtain
weak convergence and convergence of *every* positive real moment of
physical gyration. The limit's support tails follow from its weak law;
no integrability or support assumption on the limit is separately used. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory
open scoped ENNReal Topology
attribute [local instance] shapeWeakMeasurable shapeWeakBorel

def shapeGyration (μ : FiniteMeasure (ℝ×ℝ)) : ℝ := Real.sqrt (shapeGyrationObservable μ)

def scaledShapeGyration (μ : FiniteMeasure (ℝ×ℝ)) : ℝ := shapeGyration μ/3

theorem measurable_shapeGyration : Measurable shapeGyration :=
  Real.continuous_sqrt.measurable.comp measurable_shapeGyrationObservable

theorem measurable_scaledShapeGyration : Measurable scaledShapeGyration :=
  measurable_shapeGyration.div_const _

theorem shapeGyration_nonneg (μ : FiniteMeasure (ℝ×ℝ)) : 0≤shapeGyration μ := Real.sqrt_nonneg _

theorem shapeGyration_le_on_good {k : ℕ} {μ : FiniteMeasure (ℝ×ℝ)} (h : μ∈shapeGood k) :
    shapeGyration μ≤2*(k:ℝ) := by
  let : IsProbabilityMeasure (μ:Measure (ℝ×ℝ)) := ⟨by rw [←FiniteMeasure.ennreal_mass,h.1,ENNReal.coe_one]⟩
  have H := Shape.pairGyrationSq_le_radius (μ:Measure (ℝ×ℝ)) continuous_shapePhysicalChart.measurable
    (Nat.cast_nonneg k) h.2
  rw [shapeGyration,shapeGyrationObservable_eq_pair h]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  nlinarith [H.2,sq_nonneg (k:ℝ)]

theorem scaledGyration_tail {ν : ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))} {C c : ℝ}
    (hC : 1≤C) (hct : ∀ k : ℕ, (ν:Measure (FiniteMeasure (ℝ×ℝ))) (shapeGood k)ᶜ≤
      ENNReal.ofReal (C*Real.exp (-c*k))) (k : ℕ) :
    (ν.map scaledShapeGyration : Measure ℝ) {x | (k:ℝ)≤x}≤ENNReal.ofReal (C*Real.exp (-c*k)) := by
  by_cases hk : k=0
  · subst k
    simp only [Nat.cast_zero,mul_zero,Real.exp_zero,mul_one]
    calc
      _ ≤ (ν.map scaledShapeGyration : Measure ℝ) univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
      _ ≤ _ := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hC
  · have hm : MeasurableSet {x : ℝ | (k:ℝ)≤x} := measurableSet_Ici
    rw [ProbabilityMeasure.map_apply' ν measurable_scaledShapeGyration.aemeasurable hm]
    refine (measure_mono ?_).trans (hct k)
    intro μ hμ hg
    have H := shapeGyration_le_on_good hg
    have hp : (0:ℝ)<k := by exact_mod_cast Nat.pos_of_ne_zero hk
    change (k:ℝ)≤shapeGyration μ/3 at hμ
    linarith

theorem scaledGyration_nonnegative_law (ν : ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))) :
    ∀ᵐ x ∂(ν.map scaledShapeGyration : Measure ℝ), 0≤x := by
  rw [ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff measurable_scaledShapeGyration.aemeasurable (measurableSet_le measurable_const measurable_id)).mpr
  exact Eventually.of_forall fun x => div_nonneg (shapeGyration_nonneg x) (by norm_num)

theorem shapeGyration_weak_and_moments {P : ℕ→ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))}
    {ν : ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))} (weak : Tendsto P atTop (𝓝 ν))
    {C c : ℝ} (hC : 1≤C) (hc : 0<c)
    (tail : ∀ n k : ℕ, (P n:Measure (FiniteMeasure (ℝ×ℝ))) (shapeGood k)ᶜ≤
      ENNReal.ofReal (C*Real.exp (-c*k))) :
    Tendsto (fun n => (P n).map shapeGyration) atTop (𝓝 (ν.map shapeGyration)) ∧
      ∀ p : ℝ, 0<p → Tendsto (fun n => ∫ μ, (shapeGyration μ)^p ∂(P n:Measure (FiniteMeasure (ℝ×ℝ)))) atTop
        (𝓝 (∫ μ, (shapeGyration μ)^p ∂(ν:Measure (FiniteMeasure (ℝ×ℝ))))) := by
  have tν (k : ℕ) := shapeGood_tail_limit weak k (fun n => tail n k)
  have tail' : ∀ ε>0, ∃ k, (∀ n, (P n:Measure (FiniteMeasure (ℝ×ℝ))).real (shapeGood k)ᶜ≤ε) ∧
      (ν:Measure (FiniteMeasure (ℝ×ℝ))).real (shapeGood k)ᶜ≤ε := by
    intro ε hε
    have H : Tendsto (fun k : ℕ => C*Real.exp (-c*(k:ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,mul_zero] using (Real.tendsto_exp_atBot.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).const_mul C
    obtain ⟨k,hk⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp H ε hε)
    have he : C*Real.exp (-c*(k:ℝ))≤ε := by
      have Hk := hk k le_rfl
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at Hk
      exact Hk.le
    refine ⟨k,fun n => ?_,?_⟩
    · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (tail n k)).trans (by
        rwa [ENNReal.toReal_ofReal (by positivity)])
    · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (tν k)).trans (by
        rwa [ENNReal.toReal_ofReal (by positivity)])
  have W := shapeGyrationLaw_tendsto weak tail'
  have map_sqrt (μ : ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))) :
      (μ.map shapeGyrationObservable).map Real.sqrt = μ.map shapeGyration := by
    apply Subtype.ext
    change Measure.map Real.sqrt (Measure.map shapeGyrationObservable (μ:Measure (FiniteMeasure (ℝ×ℝ))))=
      Measure.map shapeGyration (μ:Measure (FiniteMeasure (ℝ×ℝ)))
    rw [Measure.map_map Real.continuous_sqrt.measurable measurable_shapeGyrationObservable]
    rfl
  have Wg : Tendsto (fun n => (P n).map shapeGyration) atTop (𝓝 (ν.map shapeGyration)) := by
    have Wg0 := ((ProbabilityMeasure.continuous_map Real.continuous_sqrt).tendsto _).comp W
    change Tendsto (fun n => ((P n).map shapeGyrationObservable).map Real.sqrt) atTop
      (𝓝 ((ν.map shapeGyrationObservable).map Real.sqrt)) at Wg0
    simpa only [map_sqrt] using Wg0
  refine ⟨Wg,?_⟩
  intro p hp
  have map_scaled (μ : ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))) :
      (μ.map shapeGyration).map (fun x : ℝ => x/3) = μ.map scaledShapeGyration := by
    apply Subtype.ext
    change Measure.map (fun x : ℝ => x/3) (Measure.map shapeGyration (μ:Measure (FiniteMeasure (ℝ×ℝ))))=
      Measure.map scaledShapeGyration (μ:Measure (FiniteMeasure (ℝ×ℝ)))
    rw [Measure.map_map (by fun_prop) measurable_shapeGyration]
    rfl
  have Ws : Tendsto (fun n => (P n).map scaledShapeGyration) atTop (𝓝 (ν.map scaledShapeGyration)) := by
    have Ws0 := ((ProbabilityMeasure.continuous_map (continuous_id.div_const (3:ℝ))).tendsto _).comp Wg
    change Tendsto (fun n => ((P n).map shapeGyration).map (fun x : ℝ => x/3)) atTop
      (𝓝 ((ν.map shapeGyration).map (fun x : ℝ => x/3))) at Ws0
    simpa only [map_scaled] using Ws0
  have H := Shape.all_positive_moments_of_weak_exp Ws (zero_le_one.trans hC) hc
    (fun n => scaledGyration_nonnegative_law (P n)) (scaledGyration_nonnegative_law ν)
    (fun n => scaledGyration_tail hC (tail n)) (scaledGyration_tail hC tν) hp
  have H' := H.const_mul ((3:ℝ)^p)
  have ieq (μ : ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))) :
      (∫ x, x^p ∂(μ.map scaledShapeGyration:Measure ℝ))=
      ∫ u, (scaledShapeGyration u)^p ∂(μ:Measure (FiniteMeasure (ℝ×ℝ))) := by
    rw [ProbabilityMeasure.toMeasure_map,integral_map measurable_scaledShapeGyration.aemeasurable]
    fun_prop
  simp only [ieq] at H'
  have equ (μ : ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))) :
      (3:ℝ)^p*(∫ u, (scaledShapeGyration u)^p ∂(μ:Measure (FiniteMeasure (ℝ×ℝ)))) =
      ∫ u, (shapeGyration u)^p ∂(μ:Measure (FiniteMeasure (ℝ×ℝ))) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun u => by
      change (3:ℝ)^p*(shapeGyration u/3)^p=(shapeGyration u)^p
      rw [←Real.mul_rpow (by norm_num : (0:ℝ)≤3) (div_nonneg (shapeGyration_nonneg u) (by norm_num))]
      congr 1; ring
  simpa only [equ] using H'

#print axioms shapeGyration_weak_and_moments
end KiwiLean.R404.Triangular
end
