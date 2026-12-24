import KiwiLean.R404.Dec24GPSRelativeOccupation
import KiwiLean.R398.ExteriorLaw

/-! Fixing the recorded exterior as well as a target hit still leaves the
interior Bernoulli coordinates available for one common independent refresh.
The extra conditioning is literal, rather than a spatial-Markov axiom. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set MeasureTheory ProbabilityTheory KiwiLean.R404.Triangular KiwiLean.R398.Arm
open scoped ENNReal Classical

theorem refresh_exterior_record {U A : Set Site} {L : ℝ} {n : ℕ} {μ : Measure Config}
    (u : U.Finite) (old : ExteriorLaw U L n μ) (a : A ⊆ disk (L-1))
    (inside : A ⊆ boxAround 0 n) :
    MeasurePreserving (fun p : Config × Config => refresh A p.1 p.2)
      (μ.prod (siteLaw critical)) μ := by
  obtain ⟨g,_,rfl⟩ := old
  let S := exteriorCoordinates U n
  let E := recordAtom S g
  let f : Config × Config → Config := fun p => refresh A p.1 p.2
  have B : MeasurableSet E := (recordAtom_local S g).measurableSet (finite_exteriorCoordinates u n)
  have mp := refresh_reach u a
  let : IsFiniteMeasure (reachLaw U L) := by unfold reachLaw; infer_instance
  have pre : f ⁻¹' E = E ×ˢ univ := by
    ext p
    have same := recordAtom_local S g (ω:=f p) (ν:=p.1) (fun z hz =>
      refresh_out (fun ha => hz.2 (inside ha)) p.1 p.2)
    exact ⟨fun h => ⟨same.mp h,mem_univ _⟩,fun h => same.mpr h.1⟩
  have product : ((reachLaw U L).restrict E).prod (siteLaw critical) =
      ((reachLaw U L).prod (siteLaw critical)).restrict (f ⁻¹' E) := by
    rw [pre,←Measure.prod_restrict,Measure.restrict_univ]
  refine ⟨mp.measurable,?_⟩
  change Measure.map f (((reachLaw U L)[|E]).prod (siteLaw critical)) = (reachLaw U L)[|E]
  unfold ProbabilityTheory.cond
  rw [Measure.prod_smul_left,Measure.map_smul _ mp.measurable.aemeasurable,product,
    ←Measure.restrict_map mp.measurable B,mp.map_eq]

theorem refreshed_exterior_marginal {Ω : Type*} [MeasurableSpace Ω] {J : Measure Ω}
    [IsProbabilityMeasure J] {g : Ω → Config} {μ : Measure Config}
    {U : Set Site} {ℓ : ℝ} {n : ℕ} (u : U.Finite) (lp : 1≤ℓ)
    (old : ExteriorLaw U (100*ℓ) n μ) (inside : inner ℓ ⊆ boxAround 0 n)
    (marg : MeasurePreserving g J μ) :
    MeasurePreserving (refreshed ℓ g) (J.prod (siteLaw critical)) μ := by
  have a : inner ℓ ⊆ disk (100*ℓ-1) := fun _ hx =>
    (show _ ≤ 50*ℓ+1 from hx).trans (by linarith only [lp])
  exact (refresh_exterior_record u old a inside).comp (marg.prod (MeasurePreserving.id _))

#print axioms refreshed_exterior_marginal
end KiwiLean.R404.GPSOccupation
end
