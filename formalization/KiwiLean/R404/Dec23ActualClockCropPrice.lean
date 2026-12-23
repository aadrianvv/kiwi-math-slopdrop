import KiwiLean.R404.Dec23HeavyRimScales
import KiwiLean.R404.Dec23SpatialAllRootCrop
/-! Single ordinary macroscopic crop, uniformly over both signed biases.
The code-loss is zero for a low-mass finite component already in the
crop, and does not assign the supercritical infinite cluster an atom. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal HeavyRim
open scoped ENNReal Classical Topology

theorem clip_code_at_every_bias {k K:ℝ}(kp:0<k)(K0:0≤K)
    (crit:∀x:Site,∀r:ℕ,0<r→ k*(r:ℝ)^(-armExponent)≤(siteLaw critical).real (fullPlaneArm x r) ∧
                   (siteLaw critical).real (fullPlaneArm x r)≤K*(r:ℝ)^(-armExponent)):
    ∃q:ℝ,0<q ∧ q≤1 ∧ ∀Z:ℝ,∃T:ℝ,1≤T ∧ ∀n:ℕ,∃A:ℝ,0<A ∧ ∀ᶠ R:ℝ in atTop,
      let m:=reservoirCoreThreshold k (8*⌈T*R⌉₊);let P:=⌊euclideanCutoffBoxScale A*R⌋₊
      Z*R^volumeExponent≤(m:ℝ) ∧ ∀p:Icc (0:ℝ) 1,
      R^armExponent*(siteLaw p).real {w|fullStatistic (cropCode m) w≠boxStatistic (cropCode m) P w}
       ≤ (R^armExponent*(siteLaw p).real (fullPlaneArm 0 ⌊R⌋₊))*(1-q)^n:=by
  obtain ⟨q,qp,q1,safe⟩:=finite_crop_probability K0 kp crit
  refine ⟨q,qp,q1,?_⟩
  intro Z
  obtain ⟨T,T1,scale⟩:=macroscopic_crop_scale kp Z
  refine ⟨T,T1,fun n=>?_⟩
  obtain ⟨A,Ap,S⟩:=scale n
  refine ⟨A,Ap,?_⟩
  filter_upwards [S,eventually_gt_atTop (0:ℝ)] with R s rp
  intro m P
  refine ⟨s.2.2.2,fun p=>?_⟩
  have h:=safe p ⌈T*R⌉₊ n P ⌊R⌋₊ s.1 s.2.1 s.2.2.1 (cropCode m) (fun v hv=>ite_eq_right (not_lt.mpr hv))
  exact (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg rp.le _)).trans_eq (by ring)
#print axioms clip_code_at_every_bias
end KiwiLean.R404.Triangular.RecordCross
end
