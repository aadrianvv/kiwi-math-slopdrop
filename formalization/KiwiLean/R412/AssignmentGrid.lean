import KiwiLean.R412.ForestAssignments

/-!
# R412: the simultaneous weighted estimate for actual assignments

Take any finite family of deterministic stars, balancing pairs,
edges and widths. The *only* geometry checks beyond the trial are
the local pins and the star endpoint tests. Use the same grid on
base edges for every band, tag and assignment, including ties.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme.Trial
open Adaptive Bump Perturbation Tuples PrivateGrid

variable {X J I E : Type*} {B L : Type} [Fintype X] [Fintype J] [Fintype I] [Nonempty I]
  [Fintype E] [Fintype L] [DecidableEq L] {R : Scheme X J I B L E}
  (T : R.Trial) (H : R.LocalTests) (U : R.Pins)
  {A : Type*} [Fintype A]

abbrev Job := T.Assignment (levels (Fintype.card X)) R.M

def crowded (W : Series T.D (levels (Fintype.card X)) R.M) (F : A → T.Job)
    (r : A → ℝ) : Grid X E R.b → Prop :=
  overload (fun i => observed R.sheet.labels labelVertex T.D (r i))
    (fun i => (F i).relation W (r i)) (R.threshold (Fintype.card A))

include H U

theorem assignment_grid [Nonempty E]
    (W : Series T.D (levels (Fintype.card X)) R.M) (F : A → T.Job)
    (r : A → ℝ) (hr : ∀ i, 1 ≤ r i) :
    2 * mass (T.crowded W F r) ≤ Fintype.card (Grid X E R.b) ∧
    ∃ t : ℝ, HasSum (rejectPrefix (T.crowded W F r)) t ∧ t ≤ 2 := by
  let _ := H.connected.nonempty
  have hn := Fintype.card_pos (α := X)
  let m := gridSize (Fintype.card X)
  have hm : 0 < m := hn.trans_le (grid_bound _)
  let K := (R.M:ℝ)*separationFactor R.b R.T₀
  have hk : 1 ≤ K :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast W.pos)
      (separationFactor_one T.O.one (zero_le_one.trans H.T_large.1))
  have hd (x y : X) := (T.distance H x y).1.trans (T.distance H x y).2
  have hl (x y : X) : pdist T.D x y ≤ 2^levels (Fintype.card X) :=
    (hd x y).trans (by exact_mod_cast levels_bound _)
  have hg (i : A) (x y : X) : pdist T.D x y ≤ 24*K*m*r i := by
    have hu : (Fintype.card X:ℝ) ≤ m := by exact_mod_cast grid_bound _
    have h₁ : 1 ≤ 24*K := by linarith
    have h₂ : (0:ℝ) ≤ m := by positivity
    exact (hd x y).trans (hu.trans ((le_mul_of_one_le_left h₂ h₁).trans
      (le_mul_of_one_le_right (mul_nonneg (by linarith) h₂) (hr i))))
  have hB : 0 < R.densityFactor*R.budget := by
    rw [← T.cost_eq H,← T.budget_eq]
    exact mul_pos ((T.profileChart H).density_pos T.O.input) T.O.input.hk
  have : NeZero R.M := ⟨W.pos.ne'⟩
  have : NeZero (gridSize (Fintype.card X)) := ⟨hm.ne'⟩
  have hgood : 2 * mass (T.crowded W F r) ≤ Fintype.card (Grid X E R.b) :=
    weighted_bins hm (pdist T.D) R.auxiliary
      (fun i => observed R.sheet.labels labelVertex T.D (r i))
      (fun i => (F i).relation W (r i)) r (zero_le_one.trans hk) hB
      (fun i => zero_lt_one.trans_le (hr i)) (fun _ => observed_nn _ _ _ _)
      (fun i => Charts.observed_le (hr i) (T.ball_bound H (hr i)))
      (fun i => (F i).clustered W (r i))
      (fun i => (F i).certifies W H U hm (hr i) hl) hg
      (fun i => T.ball_bound H (hr i)) _
      (fun i x y => (hl x y).trans (le_mul_of_one_le_right (by positivity) (hr i)))
  exact ⟨hgood,expected_draws _ hgood⟩

end KiwiLean.R412.Routing.Scheme.Trial
