import KiwiLean.R007.MarkPerronTransfer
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
theorem stationary_mark_prefactors {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    let Z := state J hidden
    ∃ (θ : ℝ) (left right : Set Ω → ℝ), 0≤θ ∧
      ∀ {A : Set (Prior State)}, MeasurableSet A → ∀ {ι : Type} [Countable ι]
      (q : ι → ℝ), (∀ i,0≤q i) → ∀ {B : Set (ι → State)}, MeasurableSet B →
      Tendsto (fun t => exp (θ*t) * P.real (((prior Z 0 ⁻¹' A) ∩ window Z readout (grid t) 0)
          ∩ afterMark Z q t B)) atTop (𝓝 (right (afterMark Z q 0 B)*left (prior Z 0 ⁻¹' A))) := by
  obtain ⟨hm,hs⟩ := actual_markov_state J law
  obtain ⟨T,K,θ,δ,C,f,g,h,hk,kpair⟩ := causal_killed_asymptotic law
  obtain ⟨l,r,H⟩ := mark_perron_transfer hm hs (state_meas J hidden) (hidden_marginal law)
    (measurable_pi_apply (0:Fin 2)) (negative readout) h hk kpair
  exact ⟨θ,l,r,h.rate,H⟩
end KiwiLean.R007.Gaussian
