import KiwiLean.R007.BoundedPricePair
import KiwiLean.P4a.PerronAsymptotic
import KiwiLean.P4a.ShiftKilling
/-! Pairing an actual killed kernel with ANY bounded nonnegative endpoint
weights preserves its exact rank-one asymptotic, also for zero weights. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a
open scoped ENNReal RealInnerProductSpace Topology
abbrev BorelCap (S:Type) [MeasurableSpace S] := {u:S→ℝ // Measurable u ∧ ∀ x,u x∈Icc 0 1}
theorem weighted_perron_caps {Ω S:Type} [MeasurableSpace Ω] [MeasurableSpace S]
    {P:Measure Ω} [IsProbabilityMeasure P] {ν:Measure S} [IsFiniteMeasure ν]
    {Z:ℝ→Ω→S} (mz:∀t,Measurable (Z t)) {Aₜ:ℝ→Set Ω}
    {T:ℝ→Perron.Op ν} {K:ℝ→S×S→ℝ} {θ δ C:ℝ} {f g:Perron.V ν}
    (asympt:Perron.Asymptotic T θ δ C f g) (hk:∀t>0,KernelAction ν (K t) (T t))
    (pair:∀t>0,(P.restrict (Aₜ t)).map (fun w=>(Z 0 w,Z t w)) =
       (ν.prod ν).withDensity (fun p=>ENNReal.ofReal (K t p))) :
    ∃ (left right:BorelCap S→ℝ),∀ A B:BorelCap S,
      Tendsto (fun t=>exp (θ*t)*(∫⁻w,ENNReal.ofReal (A.val (Z 0 w))*ENNReal.ofReal (B.val (Z t w))
        ∂P.restrict (Aₜ t)).toReal) atTop (𝓝 (right B*left A)) := by
  have H (A : BorelCap S) : MemLp A.val 2 ν :=
    memLp_of_bounded (Eventually.of_forall A.property.2) A.property.1.aestronglyMeasurable 2
  let v := fun A : BorelCap S => (H A).toLp A.val
  refine ⟨(fun A => ⟪v A,f⟫),(fun B => ⟪g,v B⟫),?_⟩
  intro A B
  have L : Tendsto (fun t => ⟪v A,Perron.rescaled T θ t (v B)⟫) atTop (𝓝 (⟪g,v B⟫*⟪v A,f⟫)) := by
    have e := ((innerSL ℝ (v A)).continuous.tendsto _).comp (asympt.limit (v B))
    simpa [Perron.rank,Function.comp_def,real_inner_smul_right] using e
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change ⟪v A,exp (θ*t) • T t (v B)⟫=_
  rw [real_inner_smul_right]
  exact congrArg (fun z : ℝ => exp (θ*t)*z)
    (bounded_price_pair (hk t ht) (mz 0) (mz t) (pair t ht)
      A.property.1 B.property.1 (Eventually.of_forall A.property.2) (Eventually.of_forall B.property.2)
      (H A).coeFn_toLp (H B).coeFn_toLp)

#print axioms weighted_perron_caps
end KiwiLean.R007.Gaussian
