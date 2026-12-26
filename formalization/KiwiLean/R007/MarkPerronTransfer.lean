import KiwiLean.R007.MarkGridPair
import KiwiLean.P4a.PerronAsymptotic
/-! A rank-one killed kernel yields factorization for arbitrary past and
future path marks, including marks of zero mass. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Moving
open scoped ENNReal RealInnerProductSpace Topology
variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} {μ : Measure S} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
  [Add S] [MeasurableAdd₂ S] {Z : ℝ → Ω → S}

theorem mark_perron_transfer (hm:MarkovState Z P) (hs:StationaryState Z P)
    (mz:∀t,Measurable (Z t)) (hl:∀t,HasLaw (Z t) μ P)
    {r:S→ℝ} (mr:Measurable r) (D:Set S) {T:ℝ→Perron.Op (μ.restrict D)}
    {K:ℝ→S×S→ℝ} {θ δ C:ℝ} {f g:Perron.V (μ.restrict D)} (h:Perron.Asymptotic T θ δ C f g)
    (hk:∀t>0,KernelAction (μ.restrict D) (K t) (T t))
    (pk:∀t>0,(P.restrict (window Z r (grid t) 0)).map (fun w=>(Z 0 w,Z t w)) =
      ((μ.restrict D).prod (μ.restrict D)).withDensity (fun p=>ENNReal.ofReal (K t p))) :
    ∃ left right:Set Ω→ℝ,∀{A:Set (Prior S)},MeasurableSet A→∀{ι:Type} [Countable ι]
      (q:ι→ℝ),(∀i,0≤q i)→∀{B:Set (ι→S)},MeasurableSet B→
      Tendsto (fun t=>exp (θ*t)*P.real (((prior Z 0 ⁻¹' A)∩window Z r (grid t) 0)∩afterMark Z q t B)) atTop
        (𝓝 (right (afterMark Z q 0 B)*left (prior Z 0 ⁻¹' A))) := by
  choose v ev bv using (fun A:Set Ω=>price_L2 (mz 0) (hl 0).map_eq A D)
  refine ⟨(fun A=>⟪v A,f⟫),(fun B=>⟪g,v B⟫),?_⟩
  intro A hA ι inst q hq B hB
  let L:=prior Z 0 ⁻¹' A;let R:=afterMark Z q 0 B
  have lim:Tendsto (fun t=>⟪v L,Perron.rescaled T θ t (v R)⟫) atTop (𝓝 (⟪g,v R⟫*⟪v L,f⟫)):=by
    have H:=((innerSL ℝ (v L)).continuous.tendsto _).comp (h.limit (v R))
    simpa [Perron.rank,Function.comp_def,real_inner_smul_right] using H
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change ⟪v L,exp (θ*t) • T t (v R)⟫=_
  rw [real_inner_smul_right];apply congrArg (fun z:ℝ=>exp (θ*t)*z)
  exact mark_grid_pair ht hm hs mz hl mr (hk t ht) (pk t ht) hA q hq hB (ev L) (bv L) (ev R) (bv R)
#print axioms mark_perron_transfer
end KiwiLean.R007.Gaussian
