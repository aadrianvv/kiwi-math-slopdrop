import KiwiLean.R404.Dec23LocatedPlainDisk
import KiwiLean.R404.Dec23PlaneOrdinaryStrips
import KiwiLean.R404.Dec23UniformFisherWindow
import KiwiLean.R404.Dec23PhysicalFourSixTogether
/-! Genuine ordinary microscopic normalization and conditioned RSW
surgery for the original space, at every bounded physical signed tilt.
Only the literal critical disk amplitude and DGLZ's critical unmarked
polychromatic powers are inputs; there is no one-arm error-rate premise. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PlaneFusion
open Set Filter Real Metric MeasureTheory RecordCross ArmMenger PhysicalArm Pivotal RectPivotal KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology

theorem path_window {ι:Type*}{z:ι→PhysicalPlane}{o:ι}{lam:ℝ}(f:NearCriticalMultipointPath z o lam):
    ∀ᶠ R:ℝ in atTop,|(f.p R:ℝ)-(critical:ℝ)|≤(|lam|+1)*R^(-(3/4:ℝ)):=by
  filter_upwards [Metric.tendsto_nhds.mp f.parameter_limit 1 zero_lt_one,f.parameter_eq,eventually_gt_atTop (0:ℝ)] with R near eq rp
  have H:=abs_add_le (f.parameter R-lam) lam
  rw [sub_add_cancel] at H
  rw [Real.dist_eq] at near
  change |(f.p R:ℝ)-1/2|≤_
  rw [eq,add_sub_cancel_left,abs_mul,abs_of_nonneg (Real.rpow_nonneg rp.le _)]
  exact mul_le_mul_of_nonneg_right (by linarith only [H,near]) (Real.rpow_nonneg rp.le _)

theorem true_common_ports {ι σ:Type*}{z:ι→PhysicalPlane}{o:ι}{lam c:ℝ}
    (f:σ→NearCriticalMultipointPath z o lam)
    (paper:CriticalPaperLimits centerDisk)(hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)):
    ∀r:ℝ,0<r→∃b∈Ioc (0:ℝ) r, ∃ (C:ℝ)(q A:ℝ≥0),
      0≤C ∧ 0<q ∧ q<1 ∧ 1≤A ∧ LocatedMicroscopicArmBound f b c C ∧ MultipointOrdinaryInputs f b q A:=by
  let L:=|lam|+1
  have L0:0≤L:=by dsimp only [L];positivity
  have band:∀ᶠ r:ℝ in atTop,c/2≤r^armExponent*diskProb r ∧ r^armExponent*diskProb r≤c+1:=by
    exact (disk.eventually (Ioo_mem_nhds (half_lt_self hc) (by linarith:c<c+1))).mono fun _ h=>⟨h.1.le,h.2.le⟩
  have big:=physical_four_six_together paper (half_pos hc) band
  obtain ⟨K,K1,uni⟩:=big.1 1 zero_le_one
  obtain ⟨W,W1,all⟩:=big.1 L L0
  obtain ⟨M,D,env⟩:=critical_envelope_from_two_sided_order (half_pos hc) band
  obtain ⟨d,C,dp,Cp,micro⟩:=relocated_from_plain_disk f env K1 uni hc disk
  obtain ⟨a,u,k,U,G⟩:=joint_geometry_from_disk_limit_and_four hc disk ⟨M,D,env⟩ L0 W1 (by norm_num:(0:ℝ)<1) all
  have strip (j:σ):∀ᶠ R:ℝ in atTop,StripWindow ((f j).p R) u ⌊a*R⌋₊:=by
    filter_upwards [G.laws,path_window (f j)] with R law near
    exact (law _ near).1
  obtain ⟨q,A,qp,q1,A1,ord⟩:=ordinary_from_true_strips f G.mesh G.strip_pos strip
  intro r rp
  let b:=min r (min d a)
  have bd:b≤d:=(min_le_right _ _).trans (min_le_left _ _)
  have ba:b≤a:=(min_le_right _ _).trans (min_le_right _ _)
  refine ⟨b,⟨lt_min rp (lt_min dp G.mesh),min_le_left _ _⟩,C,q,A,Cp.le,qp,q1,A1,
    fun j v vp vb=>micro j v vp (vb.trans_le bd),?_⟩
  exact ⟨fun j v vp vb=>ord.circuit j v vp (vb.trans_le ba),
    fun j v δ ν vp hδ hν vb=>ord.armRatio j v δ ν vp hδ hν (vb.trans_le ba)⟩

#print axioms true_common_ports
end KiwiLean.R404.Triangular.PlaneFusion
