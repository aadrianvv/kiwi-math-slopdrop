import KiwiLean.R412.CleanLabel
import KiwiLean.R412.ForestScore

/-!
# R412: the final raw-score jump on one clean forest label

The radial term costs at most 200Δ times the observed size.
On every supported copy the two nets at any level cost at most
2C₀b times that size. The normalized sums already encode the
total increase needed for the score bound.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump

variable {X J I E : Type*} {B L : Type} [Fintype L] [Fintype X] [Fintype E]
  [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] (R : Scheme X J I B L E)

def loss : ℝ := 2*(1000000*R.Δ)*R.b+200*R.Δ

namespace Trial

variable {R} (T : R.Trial) (H : R.LocalTests)
  {i : J×I×X} {e : E} {x y : X}

theorem clean_metric (h : ¬(T.profileChart H).wraps T.C i)
    (hx : x ∈ R.sheet.labels.points i) (hy : y ∈ R.sheet.labels.points i)
    (he : x ∈ R.support e ∧ y ∈ R.support e) (j : Fin (R.N+1)) :
    pdist (T.O.metric j e) x y ≤
      2*(1000000*R.Δ)*(R.b*size T.D (R.sheet.labels.points i)) := by
  have hh := Charts.clean_jump (x := x) (y := y) T.O.input T.complete (T.chart_valid H) T.joint.dominates h
    (by rw [T.O.labels]; exact hx) (by rw [T.O.labels]; exact hy)
    (Nat.le_of_lt_succ j.isLt) e (fun _ => he)
  rw [T.O.labels,T.O.b_eq] at hh
  unfold profileChart at hh
  rw [T.O.bundle_metric _ _ j] at hh
  exact hh

theorem clean_score (hi : i ∈ R.sheet.labels.labels) (h : ¬(T.profileChart H).wraps T.C i)
    (hx : x ∈ R.sheet.labels.points i) (hy : y ∈ R.sheet.labels.points i)
    (he : x ∈ R.support e ∧ y ∈ R.support e) :
    |T.Bscore e x - T.Bscore e y| ≤ 2*R.T₀*(R.loss*size T.D (R.sheet.labels.points i)) := by
  have hu := one_le_size T.D (R.sheet.labels.points i)
  have hn := zero_le_one.trans hu
  apply T.O.score_bound e (mul_nonneg (by unfold loss; positivity) hn) (H.T_large.2 e)
  intro j
  unfold loss
  rw [add_mul]
  cases j with
  | none =>
    exact (H.span.radial e hi hx hy he).trans
      ((le_mul_of_one_le_right (by positivity) hu).trans (le_add_of_nonneg_left (by positivity)))
  | some j =>
    rw [mul_assoc (2*(1000000*R.Δ:ℝ))]
    exact (T.clean_metric H h hx hy he j).trans (le_add_of_nonneg_right (by positivity))

end Trial
end KiwiLean.R412.Routing.Scheme
