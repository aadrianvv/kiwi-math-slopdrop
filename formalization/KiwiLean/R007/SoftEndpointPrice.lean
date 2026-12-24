import KiwiLean.R007.FiniteEndpointLaw
import KiwiLean.R007.FinitePinMoment
/-! The free endpoint law has genuine integrability above its Hilbert–Schmidt exponent. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Matrix KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace Topology Matrix

theorem real_endpoint_super {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    SuperDensity ((noise (Fin 2)).prod (noise (Fin 2)))
      (P.map (fun ω=>(state J hidden s ω,state J hidden (s+t) ω))) := by
  let e:=MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2=>ℝ)
  have he:MeasurePreserving e (Finite.base (Fin 2⊕Fin 2)) ((noise (Fin 2)).prod (noise (Fin 2))) :=by
    unfold Finite.base noise;rw [Measure.infinitePi_eq_pi];exact measurePreserving_sumPiEquivProdPi _
  have K:=(finite_super_endpoint (innovation_pos ht)).transport e he
  have E: (Finite.law (joint (propagator t))).map e =
      P.map (fun ω=>(state J hidden s ω,state J hidden (s+t) ω)) := by
    rw [←(hidden_joint law s ht).map_eq,AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
      (hidden_joint law s ht).aemeasurable]
    rfl
  rwa [E] at K

#print axioms real_endpoint_super
end KiwiLean.R007.Gaussian
