module

public import KiwiLean.AuditC3Labels
public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.BigOperators.Field

@[expose] public section
namespace KiwiLean.AuditC3
open MeasureTheory Set
open scoped unitInterval Classical

def inClosed {V : Type*} (G : SimpleGraph V) (c v : V) : Prop := c = v ∨ G.Adj c v

/-- A vertex is counted once if it is the strict maximum of at least one closed neighborhood. -/
def chosen {V : Type*} (G : SimpleGraph V) (y : V → I) (v : V) : Prop :=
  ∃ c, inClosed G c v ∧ ∀ w, inClosed G c w → w ≠ v → y w < y v

theorem measurableSet_chosen {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    MeasurableSet {y : V → I | chosen G y v} := by
  simp only [chosen, ofPred_exists, ofPred_and, ofPred_forall]
  apply MeasurableSet.iUnion
  intro c
  refine (MeasurableSet.const _).inter (MeasurableSet.iInter fun w => ?_)
  by_cases h : inClosed G c w ∧ w ≠ v
  · simpa [h.1,h.2] using measurableSet_lt (measurable_pi_apply w) (measurable_pi_apply v)
  · by_cases h' : inClosed G c w <;> simp_all

noncomputable def chosenProbability {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℝ :=
  volume.real {y : V → I | chosen G y v}

noncomputable def expectedDistinct {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact ∫ y : V → I, ((Finset.univ.filter (chosen G y)).card : ℝ)

theorem expectedDistinct_eq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    expectedDistinct G = ∑ v, chosenProbability G v := by
  classical
  let A (v : V) : Set (V → I) := {y | chosen G y v}
  have he : ∀ y : V → I, ((Finset.univ.filter (chosen G y)).card : ℝ) =
      ∑ v, (A v).indicator (1 : (V → I) → ℝ) y := by
    intro y
    simp [A, Set.indicator, Finset.sum_boole]
  simp only [expectedDistinct, he]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun v _ => integral_indicator_one (measurableSet_chosen G v)
  · exact fun v _ => (integrable_const (1:ℝ)).indicator (measurableSet_chosen G v)

def chosenFlags {n : ℕ} (G : SimpleGraph (Fin (n+1))) (v : Fin (n+1))
    (b : Fin n → Bool) : Prop :=
  ∃ c, inClosed G c v ∧ ∀ j, inClosed G c (v.succAbove j) → b j = true

theorem chosenProbability_eq_flags {n : ℕ} (G : SimpleGraph (Fin (n+1))) (v : Fin (n+1)) :
    chosenProbability G v = ∫ x in (0:ℝ)..1, ∑ b : Fin n → Bool,
      (if b ∈ {b | chosenFlags G v b} then ∏ j, (if b j then x else 1-x) else 0) := by
  classical
  apply Eq.trans _ (iid_comparison_probability v (· ∈ {b | chosenFlags G v b}))
  apply congrArg volume.real
  ext y
  change chosen G y v ↔ chosenFlags G v (lowerFlags (y v) (y ∘ v.succAbove))
  apply exists_congr
  intro c
  apply and_congr_right
  intro _
  constructor
  · intro h j hj
    simpa [lowerFlags] using h _ hj (Fin.succAbove_ne _ _)
  · intro h w hw hne
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hne
    simpa [lowerFlags] using h j hw

#print axioms expectedDistinct_eq
#print axioms chosenProbability_eq_flags
end KiwiLean.AuditC3
