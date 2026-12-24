import KiwiLean.R007.TerminalBridgeWeight
import Mathlib.Probability.ConditionalProbability
/-! Genuine conditional law (not only a joint bound): exact
Radon--Nikodym likelihood for outside tests, followed by its
standard-Gaussian limit for a terminal consecutive geometric wing. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

theorem conditional_outside_identity {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (ν:Measure ℕ) [IsFiniteMeasure ν] (T:Ω→ℕ) (hT:Measurable T) (n:ℕ) (A:Set Ω) :
    (cond (μ.prod ν) (sizeEvent T n)).real (Prod.fst ⁻¹' A) =
      (μ.prod ν).real {z:Ω×ℕ | z.1∈A ∧ T z.1+z.2=n}/(μ.prod ν).real (sizeEvent T n) := by
  have E : MeasurableSet (sizeEvent T n) :=
    (measurableSet_singleton n).preimage ((hT.comp measurable_fst).add measurable_snd)
  have E' : sizeEvent T n ∩ (Prod.fst ⁻¹' A) = {z:Ω×ℕ | z.1∈A ∧ T z.1+z.2=n} := by
    ext z;exact and_comm
  simp only [measureReal_def,cond_apply E,E',ENNReal.toReal_mul,ENNReal.toReal_inv];ring

/-- Transfers the actual geometric local Gaussian density to the
outside marginal conditional on *exactly* the prescribed area.
A test may depend on all outside arrays, and only its residual shift
must converge; the variance scale cancels from the conditional law. -/
theorem geometric_conditioned_outside {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ]
    (N b n:ℕ→ℕ) (p:∀k,Fin (2*N k)→unitInterval) (T:ℕ→Ω→ℕ) (hT:∀j,Measurable (T j))
    (hN:∀j,1≤N j) (hdiv:Tendsto N atTop atTop)
    {δ ρ a B:ℝ} (hδ:0<δ) (hρ:0<ρ) (ha:0<a) (hB:0<B)
    (hp:∀j i,δ≤(p j i:ℝ)) (hr:∀j i,ρ≤1-(p j i:ℝ))
    (hw:∀j i,a≤scaleWeights (N j) (b j) i) (hW:∀j i,scaleWeights (N j) (b j) i≤B)
    (ξ:Ω→ℝ) (A:Set Ω) (hA:MeasurableSet A)
    (hf:∀ᵐx ∂μ,∀ᶠj in atTop,T j x≤n j)
    (hoff:∀ᵐx ∂μ,Tendsto (fun j=>(chargeMean (b j) (p j)-((n j-T j x:ℕ):ℝ))/terminalSd (N j) (b j) (p j)) atTop (𝓝 (ξ x)))
    (hpos:0<∫ x,normalDensity (ξ x) ∂μ) :
    Tendsto (fun j=>
      (cond (μ.prod (chargeLaw (b j) (p j))) (sizeEvent (T j) (n j))).real (Prod.fst ⁻¹' A))
      atTop (𝓝 ((∫ x in A,normalDensity (ξ x) ∂μ)/(∫ x,normalDensity (ξ x) ∂μ))) := by
  let s j:=terminalSd (N j) (b j) (p j)
  let Q j:=μ.prod (chargeLaw (b j) (p j))
  have NUM := geometric_bridge_weight μ N b n p T hT hN hdiv hδ hρ ha hB hp hr hw hW ξ A hA hf hoff
  have DEN := geometric_bridge_weight μ N b n p T hT hN hdiv hδ hρ ha hB hp hr hw hW ξ Set.univ MeasurableSet.univ hf hoff
  change Tendsto (fun j=>s j*(Q j).real _) atTop _ at NUM DEN
  have den : Tendsto (fun j=>s j*(Q j).real (sizeEvent (T j) (n j))) atTop (𝓝 (∫ x,normalDensity (ξ x) ∂μ)) := by
    simpa only [Set.mem_univ,true_and,Measure.restrict_univ,sizeEvent] using DEN
  have H := NUM.div den hpos.ne'
  have nz : ∀ᶠj in atTop, s j*(Q j).real (sizeEvent (T j) (n j)) ≠ 0 :=
    (den.eventually (Ioi_mem_nhds hpos)).mono fun _ ht=>ht.ne'
  refine H.congr' ?_
  filter_upwards [nz] with j hj
  rw [conditional_outside_identity μ _ (T j) (hT j)]
  have hs:s j≠0:=left_ne_zero_of_mul hj
  exact mul_div_mul_left _ _ hs

#print axioms conditional_outside_identity
#print axioms geometric_conditioned_outside
end KiwiLean.R007.BlockFourier
