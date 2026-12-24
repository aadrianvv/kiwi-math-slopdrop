import KiwiLean.R007.WhiteWeightedPair
import KiwiLean.R007.WeightedReference
/-! Genuine rank-one factorization for bounded Borel weights on the two
physical flux-pair states of the cusp white sheet. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology
theorem white_endpoint_prefactors {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ (θ : ℝ) (left right : StateCap → ℝ),0≤θ ∧ ∀ A B : StateCap,
      Tendsto (fun t => exp (θ*t) *
        (∫⁻ w in freeGrid J t,ENNReal.ofReal (A.val (fromPast (J (load 0) w) (J beginNoise w)))*
            ENNReal.ofReal (B.val (fromFuture (J (load t) w) (J (endNoise t) w))) ∂P).toReal)
        atTop (𝓝 (right B*left A)) := by
  obtain ⟨Ω',m,P',hP',J',L'⟩ := exists_family KiwiLean.P4a.Driving
  obtain ⟨θ,left,right,ht,lim⟩ := weighted_reference_prefactor L'
  refine ⟨θ,left,right,ht,?_⟩
  intro A B
  apply (lim A B).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t h
  have E := equal_weighted_readout law L' h
    (F:=fun a b => ENNReal.ofReal (A.val a)*ENNReal.ofReal (B.val b))
    ((A.property.1.comp measurable_fst).ennreal_ofReal.mul (B.property.1.comp measurable_snd).ennreal_ofReal)
  exact congrArg (fun z : ℝ≥0∞ => exp (θ*t)*z.toReal) E.symm
#print axioms white_endpoint_prefactors
end KiwiLean.R007.Gaussian
