import KiwiLean.P5d.SimpleSteps

/-! A concrete nonempty realization of the signed-axis model. -/
namespace KiwiLean.P5d.Simple
open MeasureTheory ProbabilityTheory Finset
noncomputable section

variable {d : ℕ}

theorem directions_probability (hd : 0 < d) : IsProbabilityMeasure (directions d) := by
  constructor
  unfold directions
  rw [Measure.uniformOfFinset_apply]
  have hsum : (univ : Finset (Direction d)).card = d*2 := by simp [Direction]
  simp only [Set.mem_univ,filter_true,hsum]
  exact ENNReal.div_self (by positivity) (ENNReal.natCast_ne_top _)

theorem signed_axis_model (hd : 0 < d) :
    ∃ Q : ProbabilityMeasure (ℕ → Direction d),
      iIndepFun (fun n (y : ℕ → Direction d) ↦ y n) (Q : Measure (ℕ → Direction d)) ∧
      ∀ n : ℕ, HasLaw (fun y : ℕ → Direction d ↦ y n) (directions d)
        (Q : Measure (ℕ → Direction d)) := by
  have := directions_probability hd
  refine ⟨⟨Measure.infinitePi (fun _ : ℕ ↦ directions d),inferInstance⟩,?_,?_⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ directions d)
      (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  · intro n
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ directions d) n).hasLaw

#print axioms signed_axis_model
end
end KiwiLean.P5d.Simple
