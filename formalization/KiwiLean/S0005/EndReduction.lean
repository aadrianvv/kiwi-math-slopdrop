import KiwiLean.S0005.EndCompact
import KiwiLean.S0005.EndTimes
import KiwiLean.S0005.Ranked

/-! # Terminal-point recovery from two Brownian cut-point properties

The reduction uses the law on continuous paths. It does not impose
any regularity assumptions on the underlying probability space. -/
noncomputable section
namespace KiwiLean.S0005
open Set MeasureTheory Ends
set_option autoImplicit false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℝ → Ω → ℂ}

theorem Brownian.path_version (h : Brownian μ W) :
    ∃ w : Ω → PathSpace, Measurable w ∧ ∀ᵐ ω ∂μ, ∀ t : unitInterval, w ω t = W t ω := by
  classical
  obtain ⟨N,sub,m,z⟩ := exists_measurable_superset_of_null (ae_iff.mp h.continuous)
  have c (ω : Ω) (b : ω ∉ N) : Continuous (fun t : unitInterval => W t ω) := by
    have h : ContinuousOn (fun s => W s ω) (Icc 0 1) := by_contra fun ng => b (sub ng)
    exact continuousOn_iff_continuous_domRestrict.mp h
  let w : Ω → PathSpace := fun ω => if b : ω ∈ N then 0 else ⟨_,c ω b⟩
  refine ⟨w,ContinuousMap.measurable_iff_eval.mpr ?_,?_⟩
  · intro t
    have e : (fun ω => w ω t) = (fun ω => if ω ∈ N then 0 else W t ω) := by
      funext ω
      by_cases n : ω ∈ N <;> simp [w,n]
    rw [e]
    exact Measurable.ite m measurable_const (h.at_meas _)
  have a : ∀ᵐ ω ∂μ, ω ∉ N := by simpa [ae_iff] using z
  exact a.mono fun ω n t => by simp [w,n]

variable [IsProbabilityMeasure μ]

theorem Brownian.recover_of_cut_properties (h : Brownian μ W)
    {w : Ω → PathSpace} (m : Measurable w)
    (version : ∀ᵐ ω ∂μ, ∀ t : unitInterval, w ω t = W t ω)
    (simple : ∀ᵐ f ∂μ.map w, SimpleCuts f)
    (cuts : ∀ᵐ f ∂μ.map w, CutTimes f) :
    ∃ D : AngularLaw → ℂ, @Measurable _ _ (borel AngularLaw) _ D ∧
      ∀ᵐ ω ∂μ, D (angular (fun t => W t ω)) = W 1 ω := by
  have start : ∀ᵐ f ∂μ.map w, f 0 = 0 := by
    rw [ae_map_iff m.aemeasurable (measurableSet_eq_fun
      ((show Continuous (fun f : PathSpace => f 0) by fun_prop).measurable) measurable_const)]
    filter_upwards [version,h.start] with ω v a
    exact (v 0).trans a
  have good : ∀ᵐ f ∂μ.map w, Good f := by
    filter_upwards [start,simple,cuts] with f a b c
    exact ⟨a,b,c.tail⟩
  obtain ⟨D,mD,eD⟩ := Ends.recover_endpoint good
  obtain ⟨T,mT,eT⟩ := h.recover_trace
  let : MeasurableSpace Trace := borel Trace
  have : BorelSpace Trace := ⟨rfl⟩
  have y : ∀ᵐ ω ∂μ, D (imagePath (w ω)) = w ω 1 := by
    exact (ae_map_iff m.aemeasurable (measurableSet_eq_fun (mD.comp imagePath_cont.measurable)
      ((show Continuous (fun f : PathSpace => f 1) by fun_prop).measurable))).mp eD
  refine ⟨D ∘ T,mD.comp mT,?_⟩
  filter_upwards [version,eT,y] with ω v t a
  have eq : T (angular (fun s => W s ω)) = imagePath (w ω) := by
    apply SetLike.coe_injective
    rw [t]
    change _ = range (w ω)
    ext z
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨⟨s,hs⟩,v _⟩
    rintro ⟨s,rfl⟩
    exact ⟨s,s.property,(v s).symm⟩
  rw [Function.comp_apply,eq,a,v]
  rfl

#print axioms Brownian.recover_of_cut_properties
end KiwiLean.S0005
