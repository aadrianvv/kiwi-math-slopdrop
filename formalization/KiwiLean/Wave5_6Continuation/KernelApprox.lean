import KiwiLean.Wave5_6Continuation.BoundedMeas
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace KiwiLean.Wave5_6.Continuation
noncomputable section
open MeasureTheory
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (μ : Measure Y) [IsProbabilityMeasure μ]

def BM.eval (x : X) : BM X →L[ℂ] ℂ :=
  let L : BM X →ₗ[ℂ] ℂ :=
    { toFun := fun f => f.val x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  L.mkContinuous 1 (fun f => by rw [one_mul]; exact BM.bound f x)

def evalGrid {n : ℕ} (rep : Fin n → X) : BM X →L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi (fun i => BM.eval (rep i))

def samplePullback {n : ℕ} (c : X → Fin n) (hc : Measurable c) :
    (Fin n → ℂ) →L[ℂ] BM X :=
  let L : (Fin n → ℂ) →ₗ[ℂ] BM X :=
    { toFun := fun v => BM.ofBound (fun x => v (c x)) ((Measurable.of_discrete).comp hc) ‖v‖
        (fun x => norm_le_pi_norm v (c x))
      map_add' := by intro f g; apply BM.ext; intro x; rfl
      map_smul' := by intro z f; apply BM.ext; intro x; rfl }
  L.mkContinuous 1 (fun v => by
    rw [one_mul]
    exact BM.norm_le (f:=L v) (norm_nonneg _) (fun x => norm_le_pi_norm v (c x)))

def columnKernel (K : X × Y → ℂ) (hK : Measurable K) (hK1 : ∀ p, ‖K p‖ ≤ 1) : BM Y →L[ℂ] BM X :=
  kernelOperator μ K hK hK1 Prod.snd measurable_snd

/-- Uniform small measure of the exceptional sections gives an operator
norm bound for sampling the output variable at finitely many points. -/
theorem columnKernel_approx {n : ℕ} (K : X × Y → ℂ) (hK : Measurable K)
    (hK1 : ∀ p, ‖K p‖ ≤ 1) (c : X → Fin n) (hc : Measurable c) (rep : Fin n → X)
    (bad : X → Set Y) (hbad : ∀ x, MeasurableSet (bad x)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hVol : ∀ x, μ.real (bad x) ≤ δ)
    (hSame : ∀ x y, y ∉ bad x → K (x,y) = K (rep (c x),y)) :
    ‖columnKernel μ K hK hK1 -
      (samplePullback c hc).comp ((evalGrid rep).comp (columnKernel μ K hK hK1))‖ ≤ 2*δ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  apply BM.norm_le (by positivity)
  intro x
  simp only [columnKernel]
  change ‖(∫ y, K (x,y) * f.val y ∂μ) -
      (∫ y, K (rep (c x),y) * f.val y ∂μ)‖ ≤ 2*δ*‖f‖
  rw [← integral_sub (integrable_kernel_slice μ hK hK1 (A:=Prod.snd) measurable_snd f x)
    (integrable_kernel_slice μ hK hK1 (A:=Prod.snd) measurable_snd f (rep (c x)))]
  let d : Y → ℝ := (bad x).indicator (fun _ => 2 * ‖f‖)
  have hI : Integrable d μ := (integrable_const _).indicator (hbad x)
  have key (y : Y) : ‖K (x,y) * f.val y - K (rep (c x),y) * f.val y‖ ≤ d y := by
    by_cases hy : y ∈ bad x
    · rw [show d y = 2*‖f‖ from Set.indicator_of_mem hy _]
      calc _ ≤ ‖K (x,y) * f.val y‖ + ‖K (rep (c x),y) * f.val y‖ := norm_sub_le _ _
           _ ≤ ‖f‖ + ‖f‖ := add_le_add
                 ((norm_mul ..).trans_le ((mul_le_of_le_one_left (norm_nonneg _) (hK1 _)).trans (BM.bound f y)))
                 ((norm_mul ..).trans_le ((mul_le_of_le_one_left (norm_nonneg _) (hK1 _)).trans (BM.bound f y)))
           _ = _ := by ring
    · rw [hSame x y hy,sub_self,norm_zero,show d y = 0 from Set.indicator_of_notMem hy _]
  calc _ ≤ ∫ y, d y ∂μ := norm_integral_le_of_norm_le hI (Filter.Eventually.of_forall key)
       _ = μ.real (bad x) * (2*‖f‖) := by
          rw [show d = _ from rfl,integral_indicator (hbad x),setIntegral_const]
          rfl
       _ ≤ 2*δ*‖f‖ := by
          have H := mul_le_mul_of_nonneg_right (hVol x) (show 0 ≤ 2*‖f‖ by positivity)
          linarith

#print axioms columnKernel_approx
end
end KiwiLean.Wave5_6.Continuation
