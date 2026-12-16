import KiwiLean.R403OrbitKernel
import KiwiLean.R403BandSpace
import Mathlib.Topology.ContinuousMap.Compact

/-! A jointly continuous scalar hull kernel supported in a uniform bounded
distance induces an operator-norm continuous compactly supported multiplier. -/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal

namespace KiwiLean.R403.Transfer

variable {E X : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

private theorem choose_multiplier (q : C(X, ℂ)) :
    ∃ B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, ∀ f, ∀ᵐ x ∂μ, B f x = q x * f x :=
  Band.multiplier q.continuous.measurable (Eventually.of_forall q.norm_coe_le_norm)

private noncomputable def multiplier (q : C(X, ℂ)) := (choose_multiplier (μ := μ) q).choose

private theorem coe_multiplier (q : C(X, ℂ)) (f : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, multiplier q f x = q x * f x :=
  (choose_multiplier (μ := μ) q).choose_spec f

private theorem norm_multiplier_sub (p q : C(X, ℂ)) :
    ‖multiplier (μ := μ) p - multiplier q‖ ≤ ‖p - q‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (multiplier (μ := μ) p f) (multiplier q f),
    coe_multiplier p f,coe_multiplier q f] with x hs hp hq
  change ‖(multiplier p f - multiplier q f) x‖ ≤ _
  rw [hs, Pi.sub_apply,hp,hq,← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right ((p-q).norm_coe_le_norm x) (norm_nonneg _)

theorem Kernel.continuous_multiplier (k : Kernel E X)
    (h : Continuous (Function.uncurry k.k))
    (support : ∃ R : ℝ, ∀ ω y, R ≤ ‖y‖ → k.k ω y = 0) :
    ∃ B : E → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ,
      (∀ y f, ∀ᵐ ω ∂μ, B y f ω = k.k ω y * f ω) ∧
        Continuous B ∧ HasCompactSupport B := by
  let c (y : E) : C(X, ℂ) := ⟨fun ω => k.k ω y,
    h.comp (continuous_id.prodMk continuous_const)⟩
  have hc : Continuous c := ContinuousMap.continuous_of_continuous_uncurry c
    (h.comp continuous_swap)
  have hlip : LipschitzWith 1 (multiplier (μ := μ) : C(X, ℂ) → _) :=
    LipschitzWith.of_dist_le_mul fun p q => by
      simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using norm_multiplier_sub (μ := μ) p q
  refine ⟨fun y => multiplier (c y), fun y => coe_multiplier (c y), hlip.continuous.comp hc, ?_⟩
  obtain ⟨R,hR⟩ := support
  apply HasCompactSupport.intro (isCompact_closedBall (0 : E) R)
  intro y hy
  ext f : 1
  apply Lp.ext
  filter_upwards [coe_multiplier (c y) f,Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ)] with x hx hzero
  change multiplier (c y) f x = (0 : Lp ℂ 2 μ) x
  have hb : R ≤ ‖y‖ := by
    apply le_of_lt
    simpa [Metric.mem_closedBall,dist_eq_norm] using hy
  rw [hx,hzero]
  change k.k x y * f x = 0
  rw [hR x y hb,zero_mul]

#print axioms Kernel.continuous_multiplier

end KiwiLean.R403.Transfer
