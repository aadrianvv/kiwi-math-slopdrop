import KiwiLean.R007.ExactAreaGivenCutsCLT
import KiwiLean.R007.IndependentSizeReserve

/-! The integer area posterior behind the sign-conditioned CLT. Every
atom is a genuine joint Gibbs event divided by its all-cut probability;
the rescaled law is its exact affine image. We also identify that
conditioning event as a function of the signed contrast row alone. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

def sizeGivenCutsLaw {M:ℝ} (p:0<M) (d:ℕ):ProbabilityMeasure ℕ :=
  ⟨(ProbabilityTheory.cond (pairLaw (boltzTilt M p) d) (event d)).map (sizeOfArrays d),
   (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
      (cond_isProbabilityMeasure (all_signs_nonzero _ _))⟩

theorem size_posterior_push {M:ℝ}(p:0<M)(d:ℕ):
    (areaGivenCutsLaw p d:Measure ℝ)=(sizeGivenCutsLaw p d:Measure ℕ).map (fun n:ℕ=>
      ((n:ℝ)-typicalArea d (-1/M))/(M*sqrt M)):=by
  change _=((ProbabilityTheory.cond (pairLaw (boltzTilt M p) d) (event d)).map (sizeOfArrays d)).map _
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

theorem size_posterior_atom {M:ℝ}(p:0<M)(d j:ℕ):
    (sizeGivenCutsLaw p d:Measure ℕ).real {j} =
      (pairLaw (boltzTilt M p) d).real {v|v∈event d ∧ sizeOfArrays d v=j}/signPrice p d:=by
  rw [measureReal_def]
  change (((ProbabilityTheory.cond (pairLaw (boltzTilt M p) d) (event d)).map (sizeOfArrays d)) {j}).toReal = _
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    cond_apply (Set.to_countable _).measurableSet,ENNReal.toReal_mul,ENNReal.toReal_inv]
  rw [div_eq_inv_mul]
  rfl

theorem event_as_contrast (d:ℕ):event d=contrastRow ⁻¹' {D:Fin d→ℤ|passes (fun _=>0) D}:=by
  ext v
  rw [accepted_iff]
  change (∀k≤d, 0≤rdgap k v) ↔ passes (fun _=>0) (contrastRow v)
  constructor
  · intro H k hk;have A:=H k hk;unfold rdgap at A;rw [contrast_cut];simp only[Nat.cast_zero,add_zero]
    exact sub_nonpos.mpr (by exact_mod_cast sub_nonneg.mp A)
  · intro H k hk;have A:=H k hk;rw [contrast_cut] at A;simp only[Nat.cast_zero,add_zero] at A
    exact sub_nonneg.mpr (by exact_mod_cast sub_nonpos.mp A)

theorem true_contrast_price {M:ℝ} (p:0<M) (d:ℕ):
    (contrastLaw (boltzTilt M p) d).real {D:Fin d→ℤ|passes (fun _=>0) D}=signPrice p d:=by
  let E:Set (Fin d→ℤ):={D|passes (fun _=>0) D}
  let mp:MeasurePreserving (@contrastRow d) (pairLaw (boltzTilt M p) d) (contrastLaw (boltzTilt M p) d):=
    measurePreserving_fst.comp (every_signed_cut_and_independent_minimum _ _)
  rw [signPrice,event_as_contrast]
  exact (congrArg ENNReal.toReal (mp.measure_preimage (Set.to_countable E).measurableSet.nullMeasurableSet)).symm

#print axioms true_contrast_price
#print axioms size_posterior_push
end KiwiLean.R007.BlockFourier.Temperature

