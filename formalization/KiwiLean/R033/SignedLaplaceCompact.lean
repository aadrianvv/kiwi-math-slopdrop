import KiwiLean.R033.SignedLaplaceKernel
import Mathlib.Analysis.Normed.Module.WeakDual

/-! Compactness for signed-frequency paths. The bound is on the
physical primitive before performing any Laplace transform. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set Filter Real
open scoped unitInterval Topology

abbrev LaplaceBall (D : ℝ) :=
  ↥(WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(I,ℝ)) D)

theorem laplace_pair_cont (D : ℝ) :
    Continuous (fun p : LaplaceBall D × ℝ => p.1.val (laplaceKernel p.2)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let f := fun q : LaplaceBall D × ℝ => laplaceKernel q.2 - laplaceKernel p.2
  have cf : Continuous f := (laplaceKernel_cont.comp continuous_snd).sub continuous_const
  have tf : Tendsto (fun q => D * ‖f q‖) (𝓝 p) (𝓝 0) := by
    simpa only [Pi.mul_apply,f,sub_self,norm_zero,mul_zero] using!
      (continuous_const.mul cf.norm : Continuous (fun q => D * ‖f q‖)).tendsto p
  have tg : Tendsto (fun q : LaplaceBall D × ℝ => q.1.val (f q)) (𝓝 p) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun q => norm_nonneg _) (fun q => ?_) tf
    have B : ‖WeakDual.toStrongDual q.1.val‖ ≤ D := by
      exact (dist_zero_right (WeakDual.toStrongDual q.1.val)).symm.le.trans (Metric.mem_closedBall.mp
        (show WeakDual.toStrongDual q.1.val ∈ Metric.closedBall (0 : LaplaceDual) D from q.1.property))
    exact ((WeakDual.toStrongDual q.1.val).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right B (norm_nonneg _))
  have ch : Continuous (fun q : LaplaceBall D × ℝ => q.1.val (laplaceKernel p.2)) :=
    (WeakDual.eval_continuous _).comp (continuous_subtype_val.comp continuous_fst)
  simpa only [ContinuousAt,f,map_sub,sub_add_cancel,zero_add] using tg.add (ch.tendsto p)

def laplaceCompact (D : ℝ) : Set C(ℝ,ℝ) :=
  {y | ∃ a b : LaplaceDual, ‖a‖ ≤ D ∧ ‖b‖ ≤ D ∧ y = laplaceRead a b}

theorem laplace_compact (D : ℝ) : IsCompact (laplaceCompact D) := by
  let _ : CompactSpace (LaplaceBall D) := isCompact_iff_compactSpace.mp
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ C(I,ℝ)) D)
  let g := fun p : LaplaceBall D × LaplaceBall D =>
    laplaceRead (WeakDual.toStrongDual p.1.val) (WeakDual.toStrongDual p.2.val)
  have cg : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact ((laplace_pair_cont D).comp
      (continuous_fst.fst.prodMk continuous_snd)).add (continuous_snd.mul
        ((laplace_pair_cont D).comp (continuous_fst.snd.prodMk continuous_snd)))
  have eq : laplaceCompact D = range g := by
    ext y
    constructor
    · rintro ⟨a,b,ha,hb,rfl⟩
      have mem (a : LaplaceDual) (ha : ‖a‖ ≤ D) :
          WeakDual.toStrongDual (StrongDual.toWeakDual a) ∈ Metric.closedBall (0 : LaplaceDual) D :=
        Metric.mem_closedBall.mpr ((dist_zero_right a).le.trans ha)
      exact ⟨(⟨StrongDual.toWeakDual a,mem a ha⟩,⟨StrongDual.toWeakDual b,mem b hb⟩),rfl⟩
    · rintro ⟨⟨a,b⟩,rfl⟩
      have mem (a : LaplaceBall D) : ‖WeakDual.toStrongDual a.val‖ ≤ D :=
        (dist_zero_right (WeakDual.toStrongDual a.val)).symm.le.trans (Metric.mem_closedBall.mp a.property)
      exact ⟨_,_,mem a,mem b,rfl⟩
  rw [eq]
  exact isCompact_range cg

#print axioms laplace_compact
end KiwiLean.R033
