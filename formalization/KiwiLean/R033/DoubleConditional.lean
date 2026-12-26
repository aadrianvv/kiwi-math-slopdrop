import KiwiLean.R033.DoubleWindow
import KiwiLean.R033.DoubleCompactLimit

/-! Conditional double-slab samples consist of two independent copies
of the conditioned history, and the untouched auxiliary noise. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def doubleConditional (F : FBM.{0} (1/2)) (G : PathLaw stationary) (l : ℝ) (K : ℕ) (D : ℝ) :=
  ProbabilityTheory.cond (doubleMeasure F G K) (doubleCap F G l K D)

theorem double_conditional_prod (F : FBM.{0} (1/2)) (G : PathLaw stationary)
    (l : ℝ) (K : ℕ) (D : ℝ) :
    let U := ProbabilityTheory.cond (reverseWindowMeasure F K)
      (reverseWindowEvent F l 0 K (exteriorCap D))
    doubleConditional F G l K D = (U.prod U).prod G.μ := by
  intro U
  unfold U
  rw [←conditioned_square]
  unfold doubleConditional doubleMeasure doubleCap ProbabilityTheory.cond
  dsimp only
  rw [Measure.prod_prod,measure_univ,mul_one,←Measure.prod_restrict,
    Measure.restrict_univ,Measure.prod_smul_left]

theorem double_cap_mass (F : FBM.{0} (1/2)) (G : PathLaw stationary)
    (l : ℝ) (K : ℕ) (D : ℝ) :
    (doubleMeasure F G K).real (doubleCap F G l K D) = (exteriorPrice F l K (exteriorCap D))^2 := by
  simp only [doubleMeasure,doubleCap,exteriorPrice,measureReal_def,Measure.prod_prod,measure_univ,
    mul_one,ENNReal.toReal_mul,sq]

theorem double_conditional_preserving {F : FBM.{0} (1/2)}
    {P : ℕ → ProbabilityMeasure ReverseHistory} {l : ℕ → ℝ} {K : ℕ → ℕ} {D : ℝ}
    (p : WindowHistories F P 0 l K (fun _ => exteriorCap D)) (G : PathLaw stationary) (n : ℕ) :
    MeasurePreserving (doubleWindow F G (l n) (K n))
      (doubleConditional F G (l n) (K n) D)
      (doubleLaw G ((P n).map (reverseAt 0)) : Measure DoubleState) := by
  have hp : MeasurePreserving (fun w => reverseWindowHistory F (l n) 0 (K n) w 0)
      (ProbabilityTheory.cond (reverseWindowMeasure F (K n))
        (reverseWindowEvent F (l n) 0 (K n) (exteriorCap D)))
      ((P n).map (reverseAt 0) : Measure C(ℝ,ℝ)) :=
    (MeasurePreserving.mk (reverseAt_continuous 0).measurable rfl).comp (p.law n)
  rw [double_conditional_prod]
  exact (hp.prod hp).prod (joinPathLaw_preserving G)

theorem double_conditional_compact (F : FBM.{0} (1/2)) (G : PathLaw stationary)
    {l : ℕ → ℝ} {K : ℕ → ℕ} (wide : ∀ n, l n ≤ reverseClock 0 1)
    (cover : ∀ n, reverseClock 0 (K n) ≤ l n) (grow : Tendsto l atTop atBot)
    {D J : ℝ} (dp : 0 ≤ D) (jp : 0 ≤ J) :
    ∃ c : ℝ, Tendsto (fun n => (doubleConditional F G (l n) (K n) D).real
      (doubleWindow F G (l n) (K n) ⁻¹' doubleTest (exp (l n)) J)) atTop (𝓝 c) := by
  obtain ⟨P,p⟩ := exterior_histories F wide cover grow dp
  obtain ⟨μ,weak,_⟩ := p.convergence (exteriorCap_cont D)
    (fun t _ => exteriorCap_nonneg dp t) (fun _ => Eventually.of_forall fun _ _ _ => rfl)
  have lim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P μ weak
    (reverseAt_continuous 0)
  refine ⟨_,(double_compact_limit G lim (tendsto_exp_atBot.comp grow) jp).congr fun n => ?_⟩
  exact congrArg ENNReal.toReal ((double_conditional_preserving p G n).measure_preimage
    (doubleTest_meas ..).nullMeasurableSet).symm

#print axioms double_conditional_compact
end KiwiLean.R033
