import KiwiLean.R398.PeelTerminal

/-!
# Summing failure probabilities at different stopping histories

The terminal label is arbitrary. No independence between different
terminal cells is needed: the failure probability in each cell is
weighted by its own mass and the cells partition the full space.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real Cardy
open scoped Topology
noncomputable section

def branch {U : Set Site} (T : Trace U) (i : Fin T.width) : Set Config :=
  {ω | T.label T.height ω = i}

theorem branch_measurable {U : Set Site} (T : Trace U) (fin : U.Finite) (i : Fin T.width) :
    MeasurableSet (branch T i) :=
  measurableSet_eq_fun (finite_local_measurable fin (T.locality _)) measurable_const

theorem branch_pairwise {U : Set Site} (T : Trace U) :
    Pairwise (Function.onFun Disjoint (branch T)) := by
  intro i j ne
  exact Set.disjoint_left.mpr fun _ a b => ne (Eq.trans (Eq.symm a) b)

theorem branch_union {U : Set Site} (T : Trace U) : ⋃ i, branch T i = univ :=
  eq_univ_of_forall fun ω => mem_iUnion.mpr ⟨T.label T.height ω,rfl⟩

theorem capture {U : Set Site} (T : Trace U) {ε δ e : ℝ} (fin : U.Finite)
    (dp : 0 ≤ δ) (small : δ ≤ 1/2) (ep : 0 ≤ e)
    (ends : ∀ i, (branch T i).Nonempty →
      Terminal U (branch T i) (T.state T.height i) ε δ e) :
    Captures U T.terminal ε (2*δ) e := by
  have one (i : Fin T.width) :
      ∃ F : Set Config, MeasurableSet F ∧ F ⊆ branch T i ∧
        (siteLaw critical).real F ≤ (siteLaw critical).real (branch T i) * e ∧
        ∀ ω ∈ branch T i, ω ∉ F →
          LongStop U (T.state T.height i) ω ∨ TipStop U ε (2*δ) (T.state T.height i) ω := by
    by_cases ne : (branch T i).Nonempty
    · exact (ends i ne).local_capture fin (branch_measurable T fin i) dp small ep
    · refine ⟨∅,MeasurableSet.empty,empty_subset _,?_,fun ω mem => (ne ⟨ω,mem⟩).elim⟩
      rw [measureReal_empty]
      exact mul_nonneg measureReal_nonneg ep
  choose F mf sub budget ok using one
  refine ⟨⋃ i, F i, MeasurableSet.iUnion mf,?_,?_⟩
  · have disj : Pairwise (Function.onFun Disjoint F) :=
      fun i j ne => Disjoint.mono (sub i) (sub j) (branch_pairwise T ne)
    rw [measureReal_iUnion_fintype disj mf]
    refine (Finset.sum_le_sum (fun i _ => budget i)).trans ?_
    rw [← Finset.sum_mul,← measureReal_iUnion_fintype (branch_pairwise T)
      (branch_measurable T fin),branch_union,probReal_univ,one_mul]
  · intro ω good
    exact ok (T.label T.height ω) ω rfl fun bad => good (mem_iUnion.mpr ⟨_,bad⟩)

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
