import KiwiLean.R418.DiagonalCrossedShifts
import KiwiLean.R418.MarkerFamilyExtraction
import KiwiLean.R418.SingletonDichotomy

/-! All three singleton consequences needed by the Cameron orbit-growth
argument, derived in the original group from finite labelled liminf,
without an extra model-theoretic criterion as a hypothesis. -/
namespace KiwiLean.R418
open Filter
variable {α ι κ : Type*} [LinearOrder ι] [LinearOrder κ]

theorem finite_labelled_liminf_endless_trivial [Infinite α]
    (G : Subgroup (Equiv.Perm α)) (oligo : ∀n,Finite (TupleOrbits G α n))
    (growth : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤)
    (I : ι→α) (ind : OrbitIndiscernibleOn G I Set.univ ∅) : EndlessTrivial G I := by
  classical
  by_contra no
  obtain ⟨F,⟨A⟩⟩ := nontrivial_endless_gives_diagonal G oligo growth I ind no
  exact growth (diagonal_marker_liminf_top A oligo)

/-- The three criteria are deliberately stated as literal finite orbit
transports, including arbitrary endless subsequences in the second and
third clauses. This alone is not the global Cameron root-limit theorem. -/
theorem finite_labelled_liminf_singleton_criteria [Infinite α]
    [NoMinOrder ι] [NoMaxOrder ι] [DenselyOrdered ι]
    (G : Subgroup (Equiv.Perm α)) (oligo : ∀n,Finite (TupleOrbits G α n))
    (growth : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤)
    (I : ι→α) (ind : OrbitIndiscernibleOn G I Set.univ ∅) (J : κ→α) :
    OneCutProfiles G I ∧ EndlessTrivial G I ∧ NoDoubleBreak G I J :=
  ⟨finite_labelled_liminf_one_cut G oligo growth I ind,finite_labelled_liminf_endless_trivial G oligo growth I ind,
    finite_labelled_liminf_no_double_break G oligo growth I J⟩

#print axioms finite_labelled_liminf_endless_trivial
#print axioms finite_labelled_liminf_singleton_criteria
end KiwiLean.R418
