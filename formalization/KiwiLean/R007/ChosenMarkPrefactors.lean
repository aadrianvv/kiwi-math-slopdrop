import KiwiLean.R007.MarkMiddlePrice
import KiwiLean.R007.BoundedPricePair
import KiwiLean.R007.KilledReferenceFlow
/-! Full endpoint-cylinder asymptotic independence across a long continuously
monitored stationary Gaussian interval. The endpoint observables may depend
on the entire past and on any countable future sample, not just on the two
terminal state values. Zero-mass marks are admitted. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Moving KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace Topology
theorem chosen_mark_prefactors {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    let Z := state J hidden
    let ν := (noise (Fin 2)).restrict (negative readout)
    ∀ {T : ℝ → Perron.Op ν} {K : ℝ → State × State → ℝ} {θ δ C : ℝ} {f g : Perron.V ν},
    Perron.Asymptotic T θ δ C f g → (∀ t>0, KernelAction ν (K t) (T t)) →
    (∀ t>0,(P.restrict (window Z readout (grid t) 0)).map (fun w => (Z 0 w,Z t w)) =
        (ν.prod ν).withDensity (fun p => ENNReal.ofReal (K t p))) →
    ∃ (left right : Set Ω → ℝ),
      ∀ {A : Set (Prior State)}, MeasurableSet A → ∀ {ι : Type} [Countable ι]
      (q : ι → ℝ), (∀ i,0≤q i) → ∀ {B : Set (ι → State)}, MeasurableSet B →
      Tendsto (fun t => exp (θ*t) * P.real (((prior Z 0 ⁻¹' A) ∩ window Z readout (grid t) 0)
          ∩ afterMark Z q t B)) atTop (𝓝 (right (afterMark Z q 0 B)*left (prior Z 0 ⁻¹' A))) := by
  intro Z ν T K θ δ C f g h hk kpair
  let D := negative readout
  have mz := state_meas J hidden
  have hl := hidden_marginal law
  obtain ⟨hm,hs⟩ := actual_markov_state J law
  choose v ev bv using (fun A : Set Ω => price_L2 (mz 0) (hl 0).map_eq A D)
  refine ⟨(fun A => ⟪v A,f⟫),(fun B => ⟪g,v B⟫),?_⟩
  intro A hA ι inst q hq B hB
  let L := prior Z 0 ⁻¹' A
  let R := afterMark Z q 0 B
  have lim : Tendsto (fun t => ⟪v L,Perron.rescaled T θ t (v R)⟫) atTop
      (𝓝 (⟪g,v R⟫ * ⟪v L,f⟫)) := by
    have H := ((innerSL ℝ (v L)).continuous.tendsto _).comp (h.limit (v R))
    simpa [Perron.rank,Function.comp_def,real_inner_smul_right] using H
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change ⟪v L,exp (θ*t) • T t (v R)⟫ = _
  rw [real_inner_smul_right]
  apply congrArg (fun z : ℝ => exp (θ*t)*z)
  let W := {y : ℚ → State | ∀ i, readout (y i)≤0}
  have mw : MeasurableSet W := by
    simp only [W,ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le
      ((measurable_pi_apply (0:Fin 2)).comp (measurable_pi_apply i)) measurable_const
  have e : (fun w i => Z (grid t i) w) ⁻¹' W = window Z readout (grid t) 0 := by
    ext w
    simp only [W,window,mem_preimage,mem_ofPred_eq,zero_add]
  have E := two_mark_middle hm hs mz hl ht.le hA (grid t) (grid_mem ht.le) mw q hq hB
  dsimp only at E
  rw [e] at E
  have pair := bounded_price_pair (hk t ht) (mz 0) (mz t) (kpair t ht)
    density_meas density_meas (bv L) (bv R) (ev L) (ev R)
  exact pair.trans (congrArg ENNReal.toReal E).symm

#print axioms chosen_mark_prefactors
end KiwiLean.R007.Gaussian
