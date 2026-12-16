import KiwiLean.R412.RationalWinner
import KiwiLean.R412.StarCharts

/-!
# R412: the guarded rational pseudometric test

A candidate may be malformed. Before sampling any padding table we
can check the pseudometric identities on rationals, independently
of how the matrix was computed. A false result is impossible for a
table with the intended interpretation.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Shifts.Exact

variable {X : Type*} [Fintype X] (d : X → X → ℚ)

def metricOK := decide ((∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧
  ∀ x y z, d x z ≤ d x y + d y z)

theorem metricOK_iff : metricOK d = true ↔ ∃ D : PseudoMetricSpace X, Scores d D := by
  rw [metricOK,decide_eq_true_iff]
  constructor
  · rintro ⟨h0,h1,h2⟩
    let D : PseudoMetricSpace X := {
      dist := fun x y => d x y
      dist_self := fun x => by exact_mod_cast h0 x
      dist_comm := fun x y => by exact_mod_cast h1 x y
      dist_triangle := fun x y z => by exact_mod_cast h2 x y z }
    exact ⟨D,fun _ _ => rfl⟩
  rintro ⟨D,h⟩
  constructor
  · intro x
    exact_mod_cast (h x x).trans (pdist_zero D x)
  constructor
  · intro x y
    exact_mod_cast (h x y).trans ((pdist_sym D x y).trans (h y x).symm)
  intro x y z
  have hh := pdist_tri D x y z
  rw [← h,← h,← h] at hh
  exact_mod_cast hh

theorem Scores.metricOK {d : X → X → ℚ} {D : PseudoMetricSpace X} (h : Scores d D) :
    metricOK d = true := (metricOK_iff _).mpr ⟨_,h⟩

#print axioms metricOK_iff
end KiwiLean.R412.Shifts.Exact
