import KiwiLean.R033.PhysicalShellLaw
import KiwiLean.R033.PhysicalEventRegular
import KiwiLean.R033.ThreeReplicaPosterior
/-! Product conditioning and the pathwise four-sign window are exactly
the same sets on the original samples before taking probabilities. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
theorem physical_wall_ends (F:FBM (1/2))(h:ℕ)(S:Set ℝ)(k:ℝ→ℝ):
    physicalWall F h S k=endsEvent (physicalSignedEvent F h S k k) (physicalSignedEvent F h S k k):=by
  ext z
  simp only [physicalWall,coupledFour,endsEvent,physicalSignedEvent,observedPairEvent,Set.mem_ofPred_eq,
     ←Fin.sum_univ_eq_sum_range]
  constructor
  · intro H;exact ⟨⟨H 0,H 1⟩,H 2,H 3⟩
  · intro H i
    fin_cases i
    · exact H.1.1
    · exact H.1.2
    · exact H.2.1
    · exact H.2.2
#print axioms physical_wall_ends
end KiwiLean.R033