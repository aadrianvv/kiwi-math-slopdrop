import KiwiLean.R007.MarkMiddlePrice
import KiwiLean.R007.BoundedPricePair
import KiwiLean.P4a.WindowGrid
/-! Exact scalar product for an arbitrary Borel mark on the past, closed
window survival, and an arbitrary translated countable future event. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Moving
open scoped ENNReal RealInnerProductSpace Topology
variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} {μ : Measure S} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
  [Add S] [MeasurableAdd₂ S] {Z : ℝ → Ω → S}

theorem mark_grid_pair {ν:Measure S} [IsFiniteMeasure ν] {t:ℝ} (ht:0<t)
    (hm:MarkovState Z P) (hs:StationaryState Z P) (mz:∀t,Measurable (Z t)) (hl:∀t,HasLaw (Z t) μ P)
    {r:S→ℝ} (mr:Measurable r) {T:Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν} {K:S×S→ℝ} (hk:KernelAction ν K T)
    (pk:(P.restrict (window Z r (grid t) 0)).map (fun w=>(Z 0 w,Z t w)) =
       (ν.prod ν).withDensity (fun p=>ENNReal.ofReal (K p)))
    {A:Set (Prior S)} (hA:MeasurableSet A) {ι:Type} [Countable ι]
    (q:ι→ℝ) (hq:∀i,0≤q i) {B:Set (ι→S)} (hB:MeasurableSet B)
    {v:Lp ℝ 2 ν} (ev:⇑v=ᵐ[ν] density P (Z 0) μ (prior Z 0 ⁻¹' A))
    (bv:∀ᵐ x ∂ν,density P (Z 0) μ (prior Z 0 ⁻¹' A) x∈Icc 0 1)
    {u:Lp ℝ 2 ν} (eu:⇑u=ᵐ[ν] density P (Z 0) μ (afterMark Z q 0 B))
    (bu:∀ᵐ x ∂ν,density P (Z 0) μ (afterMark Z q 0 B) x∈Icc 0 1) :
    ⟪v,T u⟫=P.real (((prior Z 0 ⁻¹' A)∩window Z r (grid t) 0)∩afterMark Z q t B) := by
  let W := {y : ℚ → S | ∀ i, r (y i)≤0}
  have mw : MeasurableSet W := by
    simp only [W,ofPred_forall];exact MeasurableSet.iInter fun i=>measurableSet_le
      (mr.comp (measurable_pi_apply i)) measurable_const
  have e : (fun w i=>Z (grid t i) w) ⁻¹' W = window Z r (grid t) 0 := by
    ext w;simp only [W,window,mem_preimage,mem_ofPred_eq,zero_add]
  have E := two_mark_middle hm hs mz hl ht.le hA (grid t) (grid_mem ht.le) mw q hq hB
  dsimp only at E;rw [e] at E
  have pair:=bounded_price_pair hk (mz 0) (mz t) pk density_meas density_meas bv bu ev eu
  exact pair.trans (congrArg ENNReal.toReal E).symm
#print axioms mark_grid_pair
end KiwiLean.R007.Gaussian
