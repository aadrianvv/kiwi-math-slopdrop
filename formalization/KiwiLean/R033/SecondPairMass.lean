import KiwiLean.R033.SecondOfTwin

/-! Initial marks on both ends have convergent probability under the second-sign conditioning. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

theorem second_pair_mass (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) {L : ℝ} (lp : 0 ≤ L) (η : ℝ)
    {k : ℕ} {S : Set (DyadicWorld F)} (ms : InitialMark F k S) :
    let E := firstWorlds F ⁻¹' (S ×ˢ S)
    ∃ c : ℝ, Tendsto (fun n => (secondConditional F W L η (d n)).real E) atTop (𝓝 c) := by
  intro E
  obtain ⟨p,hp⟩ := second_mark_limits F W ind noise big lp η ms
  refine ⟨p*p,(hp.mul hp).congr ?_⟩
  intro n
  let h := terminalCut (d n)
  have m := secondPhysicalEvent_meas F h L η
  have pres := conditioned_preserving (first_two_of_three W) (m.prod m)
  rw [conditioned_square] at pres
  have eq := pres.measure_preimage (ms.1.prod ms.1).nullMeasurableSet
  rw [Measure.prod_prod,cond_apply' ms.1] at eq
  refine Eq.trans ?_ (congrArg ENNReal.toReal eq.symm)
  simp only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv]
  ring

#print axioms second_pair_mass
end KiwiLean.R033
