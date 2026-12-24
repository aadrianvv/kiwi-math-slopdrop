import SignedSmoothUnitGroup
import DiophantineApproximation.UnitEquationSeveral

namespace KiwiLean.P3a
open scoped BigOperators

theorem finite_signed_smooth_unit_tail (m : ℕ) (S : Finset ℕ) :
    (projectiveUnitTail m (signedSmoothGroup S)).Finite := by
  simpa only [projectiveUnitTail,Units.val_neg,Units.val_one] using
    (NumberField.finite_setOf_sum_mem_eq_one (K:=ℚ) (ι:=Fin m) (signedSmoothGroup S)
      (signedSmoothGroup_fg S) (fun _ => (-1:ℚˣ)))

theorem finite_signed_smooth_projective_patterns (m : ℕ) (S : Finset ℕ) :
    {r : Fin (m+1)→ℚ | ∃ u : Fin (m+1)→ℚˣ, (∀ i,u i∈signedSmoothGroup S) ∧ (∑ i,(u i:ℚ))=0 ∧
      (∀ I : Finset (Fin (m+1)), I ⊂ Finset.univ → I.Nonempty → (∑ j∈I,(u j:ℚ))≠0)
      ∧ r=projectivizeUnit m u}.Finite :=
  finite_unit_projective_patterns _ (finite_signed_smooth_unit_tail m S)

#print axioms NumberField.finite_setOf_sum_mem_eq_one
#print axioms finite_signed_smooth_projective_patterns
end KiwiLean.P3a
