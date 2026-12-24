import KiwiLean.R404.Dec24ShapePairEvalContinuous
import KiwiLean.R404.Dec24ShapeWeakLawSupport
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! K1613, §3: genuine two-point test estimates give nonatomicity of
almost every limiting finite spatial measure. Fatou is applied to
measurable nonnegative continuous two-point tests, so no measurable
selection of atoms or assumption about pairwise diagonal continuity is
needed. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology
attribute [local instance] shapeWeakMeasurable shapeWeakBorel

def shapeDiagonal (k : ℕ) : Set ((ℝ×ℝ)×(ℝ×ℝ)) :=
  {z | z.1=z.2 ∧ z.1∈closedBall (0:ℝ×ℝ) (k:ℝ)}

theorem measurableSet_shapeDiagonal (k : ℕ) : MeasurableSet (shapeDiagonal k) :=
  (measurableSet_eq_fun measurable_fst measurable_snd).inter
    (isClosed_closedBall.measurableSet.preimage measurable_fst)

theorem shapeDiagonal_le_pairEval {k : ℕ} (h : BoundedContinuousFunction ((ℝ×ℝ)×(ℝ×ℝ)) ℝ)
    (hn : ∀ z, 0≤h z) (cover : ∀ z∈shapeDiagonal k, 1≤h z) (μ : FiniteMeasure (ℝ×ℝ)) :
    ((μ:Measure (ℝ×ℝ)).prod (μ:Measure (ℝ×ℝ))) (shapeDiagonal k)≤ENNReal.ofReal (Shape.pairEval h μ) := by
  let ν := (μ:Measure (ℝ×ℝ)).prod (μ:Measure (ℝ×ℝ))
  rw [Shape.pairEval,ofReal_integral_eq_lintegral_ofReal (h.integrable _) (Eventually.of_forall hn)]
  calc
    ν (shapeDiagonal k) = ∫⁻ z, (shapeDiagonal k).indicator (fun _ => (1:ℝ≥0∞)) z ∂ν := by
      rw [lintegral_indicator (measurableSet_shapeDiagonal k),lintegral_const,Measure.restrict_apply_univ,one_mul]
    _ ≤ _ := lintegral_mono fun z => by
      by_cases hz : z∈shapeDiagonal k
      · rw [indicator_of_mem hz,←ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (cover z hz)
      · rw [indicator_of_notMem hz]; exact bot_le

theorem shapeDiagonal_ae_null_of_tests (Q : ProbabilityMeasure (FiniteMeasure (ℝ×ℝ)))
    {C : ℝ≥0} (cap : ∀ᵐ μ : FiniteMeasure (ℝ×ℝ) ∂(Q:Measure (FiniteMeasure (ℝ×ℝ))), μ.mass≤C) (k : ℕ)
    (h : ℕ→BoundedContinuousFunction ((ℝ×ℝ)×(ℝ×ℝ)) ℝ)
    (hn : ∀ j z, 0≤h j z) (cover : ∀ j z, z∈shapeDiagonal k → 1≤h j z)
    (small : ∀ j, (∫ μ, Shape.pairEval (h j) μ ∂(Q:Measure (FiniteMeasure (ℝ×ℝ))))≤1/((j:ℝ)+1)) :
    ∀ᵐ μ : FiniteMeasure (ℝ×ℝ) ∂(Q:Measure (FiniteMeasure (ℝ×ℝ))), ((μ:Measure (ℝ×ℝ)).prod (μ:Measure (ℝ×ℝ))) (shapeDiagonal k)=0 := by
  let f (j : ℕ) (μ : FiniteMeasure (ℝ×ℝ)) := ENNReal.ofReal (Shape.pairEval (h j) μ)
  have mf (j : ℕ) : Measurable (f j) := (Shape.continuous_pairEval (h j)).measurable.ennreal_ofReal
  have nn (j) (μ : FiniteMeasure (ℝ×ℝ)) : 0≤Shape.pairEval (h j) μ := integral_nonneg (hn j)
  have integrable (j : ℕ) : Integrable (Shape.pairEval (h j)) (Q:Measure (FiniteMeasure (ℝ×ℝ))) :=
    Integrable.of_bound (Shape.continuous_pairEval (h j)).measurable.aestronglyMeasurable ((C:ℝ)^2*‖h j‖)
      (cap.mono fun μ hμ => (Shape.pairEval_norm_le (h j) μ).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (NNReal.coe_nonneg _) (NNReal.coe_le_coe.mpr hμ) 2) (norm_nonneg _)))
  have li (j : ℕ) : (∫⁻ μ, f j μ ∂(Q:Measure (FiniteMeasure (ℝ×ℝ))))≤ENNReal.ofReal (1/((j:ℝ)+1)) := by
    rw [←ofReal_integral_eq_lintegral_ofReal (integrable j) (Eventually.of_forall (nn j))]
    exact ENNReal.ofReal_le_ofReal (small j)
  have rate : Tendsto (fun j : ℕ => ENNReal.ofReal (1/((j:ℝ)+1))) atTop (𝓝 0) := by
    have H : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have H' := tendsto_inv_atTop_zero.comp H
    change Tendsto (fun j : ℕ => ((j:ℝ)+1)⁻¹) atTop (𝓝 0) at H'
    have T : Tendsto (fun j : ℕ => ENNReal.ofReal (((j:ℝ)+1)⁻¹)) atTop (𝓝 (ENNReal.ofReal 0)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp H'
    simpa only [one_div,ENNReal.ofReal_zero] using T
  have lim0 : liminf (fun j => ∫⁻ μ, f j μ ∂(Q:Measure (FiniteMeasure (ℝ×ℝ)))) atTop≤0 := by
    exact (liminf_le_liminf (Eventually.of_forall li)).trans_eq (rate.liminf_eq)
  have F : (∫⁻ μ, liminf (fun j => f j μ) atTop ∂(Q:Measure (FiniteMeasure (ℝ×ℝ))))=0 := by
    exact le_antisymm ((lintegral_liminf_le' (fun j => (mf j).aemeasurable)).trans lim0) bot_le
  have hz := (lintegral_eq_zero_iff (Measurable.liminf mf)).mp F
  filter_upwards [hz] with μ hμ
  apply le_antisymm _ bot_le
  have H : ((μ:Measure (ℝ×ℝ)).prod (μ:Measure (ℝ×ℝ))) (shapeDiagonal k)≤liminf (fun j => f j μ) atTop :=
    le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun j => shapeDiagonal_le_pairEval (h j) (hn j) (cover j) μ)
  exact H.trans_eq hμ

theorem shapeLaw_ae_nonatomic_of_diagonal_tests (Q : ProbabilityMeasure (FiniteMeasure (ℝ×ℝ)))
    {C : ℝ≥0} (cap : ∀ᵐ μ : FiniteMeasure (ℝ×ℝ) ∂(Q:Measure (FiniteMeasure (ℝ×ℝ))), μ.mass≤C)
    (tests : ∀ k : ℕ, ∃ h : ℕ→BoundedContinuousFunction ((ℝ×ℝ)×(ℝ×ℝ)) ℝ,
      (∀ j z, 0≤h j z) ∧ (∀ j z, z∈shapeDiagonal k → 1≤h j z) ∧
      ∀ j, (∫ μ, Shape.pairEval (h j) μ ∂(Q:Measure (FiniteMeasure (ℝ×ℝ))))≤1/((j:ℝ)+1)) :
    ∀ᵐ μ : FiniteMeasure (ℝ×ℝ) ∂(Q:Measure (FiniteMeasure (ℝ×ℝ))), ∀ x, (μ:Measure (ℝ×ℝ)) {x}=0 := by
  have H (k : ℕ) : ∀ᵐ μ : FiniteMeasure (ℝ×ℝ) ∂(Q:Measure (FiniteMeasure (ℝ×ℝ))),
      ((μ:Measure (ℝ×ℝ)).prod (μ:Measure (ℝ×ℝ))) (shapeDiagonal k)=0 := by
    obtain ⟨h,hn,hc,hs⟩ := tests k
    exact shapeDiagonal_ae_null_of_tests Q cap k h hn hc hs
  have all := ae_all_iff.mpr H
  filter_upwards [all] with μ hμ
  intro x
  let k := ⌈dist x (0:ℝ×ℝ)⌉₊
  have hx : x∈closedBall (0:ℝ×ℝ) (k:ℝ) := by
    change dist x (0:ℝ×ℝ)≤k
    exact Nat.le_ceil _
  have sub : ({x}:Set (ℝ×ℝ)) ×ˢ ({x}:Set (ℝ×ℝ))⊆shapeDiagonal k := by
    rintro z ⟨hz₁,hz₂⟩
    have h1 : z.1=x := hz₁
    have h2 : z.2=x := hz₂
    exact ⟨h1.trans h2.symm,h1.symm ▸ hx⟩
  have B := (measure_mono (μ:=(μ:Measure (ℝ×ℝ)).prod (μ:Measure (ℝ×ℝ))) sub).trans_eq (hμ k)
  rw [Measure.prod_prod] at B
  exact (mul_eq_zero.mp (le_antisymm B bot_le)).elim id id

#print axioms shapeLaw_ae_nonatomic_of_diagonal_tests
end KiwiLean.R404.Triangular
end
