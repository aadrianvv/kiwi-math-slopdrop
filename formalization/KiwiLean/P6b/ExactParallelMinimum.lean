import KiwiLean.P6b.ExactMinimumCriterion
import KiwiLean.P6b.ExactInternalLower

/-! The minimum list includes the internal parallel-point construction.
Its test is entirely structural: after deleting one pivot each part
is a chain; there are no cross comparisons. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a Filter Finset
open scoped Classical
noncomputable section

def minimumScores (k : ℕ) (p : ℝ) (n : ℕ) : Set ℝ :=
  minimumValues k p n ∪ {x | ∃ (m : Fin k → ℕ) (i : Fin k) (h : ℕ),
    (∀ a, 0 < m a) ∧ (∑ a, m a) = n ∧ 1 ≤ h ∧ h + 1 ≤ m i ∧
    crossCount m + h = targetEdges p n ∧ x = ((h:ℝ)+1) * chainBase m n}

def ParallelRecipe (V : Type) [Fintype V] [PartialOrder V] (k : ℕ) (p x : ℝ) : Prop :=
  ∃ (c : V → Fin k) (i : Fin k) (h : ℕ),
    (∀ a, 0 < sizes c a) ∧ missingCount (compGraph V)ᶜ c = 0 ∧
    internalCount (compGraph V)ᶜ c = h ∧ 1 ≤ h ∧ h + 1 ≤ sizes c i ∧
    crossCount (sizes c) + h = targetEdges p (Fintype.card V) ∧ LowerStar c ∧
    x = ((h:ℝ)+1) * chainBase (sizes c) (Fintype.card V)

def MinimumRecipe (V : Type) [Fintype V] [PartialOrder V] (k : ℕ) (p x : ℝ) : Prop :=
  ChainRecipe V k p x ∨ ParallelRecipe V k p x

variable {V : Type} [Fintype V] [PartialOrder V] [Nonempty V] {k : ℕ} {p x : ℝ}

omit [Fintype V] [PartialOrder V] [Nonempty V] in
private theorem combine_counts {G : SimpleGraph V} {A B : Fintype G.edgeSet}
    {a b d : ℕ} (h : (@SimpleGraph.edgeFinset V G A).card = a)
    (h' : (@SimpleGraph.edgeFinset V G B).card + b = d) : b = d - a := by
  rw [Subsingleton.elim B A,h] at h'
  omega

private theorem comparison_target {c : V → Fin k} (hd : missingCount (compGraph V)ᶜ c = 0)
    (he : crossCount (sizes c) + internalCount (compGraph V)ᶜ c =
      targetEdges p (Fintype.card V)) :
    comparisons V = (Fintype.card V).choose 2 - targetEdges p (Fintype.card V) := by
  have hc := cross_balance (compGraph V)ᶜ c
  rw [hd,add_zero] at hc
  have hh := incomparability_edges V
  exact combine_counts (hc.trans he) hh

variable [DecidableEq V]

theorem ParallelRecipe.correct (h : ParallelRecipe V k p x) :
    comparisons V = (Fintype.card V).choose 2 - targetEdges p (Fintype.card V) ∧
    (extensions V:ℝ) = x ∧ x ∈ minimumScores k p (Fintype.card V) := by
  obtain ⟨c,i,r,hs,hd,hi,hr,hi',he,ho,rfl⟩ := h
  let : Nonempty (Fin k) := ⟨i⟩
  refine ⟨comparison_target hd (by rw [hi,he]),?_,Or.inr
    ⟨sizes c,i,r,hs,color_total c,hr,hi',he,rfl⟩⟩
  have hh := (parallel_lower c hs hd).2.mpr ho
  rw [hi] at hh
  have hf : 0 < ∏ a, ((sizes c a).factorial:ℝ) :=
    prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [chainBase,← mul_div_assoc]
  apply (eq_div_iff hf.ne').mpr
  exact_mod_cast hh

theorem MinimumRecipe.correct (h : MinimumRecipe V k p x) :
    comparisons V = (Fintype.card V).choose 2 - targetEdges p (Fintype.card V) ∧
    (extensions V:ℝ) = x ∧ x ∈ minimumScores k p (Fintype.card V) := by
  rcases h with h|h
  · obtain ⟨hc,he,hv⟩ := h.correct
    exact ⟨hc,he,.inl hv⟩
  · exact h.correct

#print axioms ParallelRecipe.correct
#print axioms MinimumRecipe.correct
end
end KiwiLean.P6b.Exact
