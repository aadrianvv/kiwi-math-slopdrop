import KiwiLean.R404.Dec23HeavyRimRead
import KiwiLean.R404.Dec23HeavyRimScales
import KiwiLean.R404.Dec23HeavyRimCutoff

/-! A uniform exponentially small crop error for all finite-volume probes
in a fixed compact bias window, in the correct microscopic one-arm units.
In particular the argument does not count the supercritical infinite
cluster as a finite cluster of approximately the volume of the crop. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross.VolumeRead
open Set Filter Real MeasureTheory HeavyRim KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology Classical

theorem uniform_compact_crop {k A:ℝ}(kp:0<k)(A0:0≤A)
    (crit:∀x:Site,∀r:ℕ,0<r→ k*(r:ℝ)^(-armExponent)≤(siteLaw critical).real (fullPlaneArm x r) ∧
                   (siteLaw critical).real (fullPlaneArm x r)≤A*(r:ℝ)^(-armExponent)):
    ∃q:ℝ,0<q ∧ q≤1 ∧ ∀(f:VolumeRead)(Z:ℝ),(∀x:ℝ,Z≤x→f.test x=0)→
        ∀n:ℕ,∃K:ℝ,0<K ∧ ∀ᶠ R:ℝ in atTop,∀p:Icc (0:ℝ) 1,
        |f.full p R-f.visible p R K|≤(R^armExponent*(siteLaw p).real (fullPlaneArm 0 ⌊R⌋₊))*(1-q)^n:=by
  obtain ⟨q,qp,q1,cut⟩:=finite_crop_probability A0 kp crit
  refine ⟨q,qp,q1,?_⟩
  intro f Z off n
  obtain ⟨T,_,sel⟩:=macroscopic_crop_scale kp Z
  obtain ⟨K,Kp,scales⟩:=sel n
  refine ⟨K,Kp,?_⟩
  filter_upwards [scales,eventually_gt_atTop (0:ℝ)] with R S rp p
  exact full_visible_heavy cut f off p rp S.1 S.2.1 S.2.2.1 S.2.2.2

#print axioms uniform_compact_crop
end KiwiLean.R404.Triangular.RecordCross.VolumeRead
