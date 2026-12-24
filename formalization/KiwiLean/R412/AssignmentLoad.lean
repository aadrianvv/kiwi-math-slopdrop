import KiwiLean.R412.AssignmentGrid

/-!
# R412: the simultaneous estimate for actual label charges

An assignment can occur in a fixed integer bin precisely when it
is eligible and its own affine coordinate is in the bin. We bound
the aggregate mass of all such labels in every observed band, not
just the mass of one representative per vertex or a fixed tie rule.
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
  (T : R.Trial) {A : Type*} [Fintype A]
  (W : Series T.D (levels (Fintype.card X)) R.M) (F : A → T.Job)
  (r : A → ℝ)

def in_bin (s : T.Job) (d : ℝ) (σ : Grid X E R.b) (k : ℤ) (x : X) :=
  s.Q.eligible s.o s.leaf s.g s.a s.b (s.scores W) {y | R.atlas.tag y = s.c} σ x ∧
  SplitTree.cell d (s.Q.location s.o s.leaf s.g s.a s.b (s.scores W) σ x) = k

def charged (σ : Grid X E R.b) (i : A) (k : ℤ) :=
  (band R.sheet.labels T.D (r i)).filter
    (fun j => T.in_bin W (F i) (r i) σ k (labelVertex j))

theorem label_mass [Nonempty X] {σ : Grid X E R.b} (h : ¬ T.crowded W F r σ)
    (i : A) (k : ℤ) :
    ∑ j ∈ T.charged W F r σ i k, R.sheet.labels.mass j < R.threshold (Fintype.card A) := by
  let P := T.in_bin W (F i) (r i) σ k
  let w := observed R.sheet.labels labelVertex T.D (r i)
  have he : ∃ x, ∀ y, P y → (F i).relation W (r i) σ x y := by
    by_cases hp : ∃ x, P x
    · obtain ⟨x,hx⟩ := hp
      exact ⟨x,fun _ hy => ⟨hx.1,hy.1,hx.2.trans hy.2.symm⟩⟩
    exact ⟨Classical.arbitrary X,fun _ hy => False.elim (hp ⟨_,hy⟩)⟩
  obtain ⟨x,hx⟩ := he
  have hh : bucket w ((F i).relation W (r i)) σ x < R.threshold (Fintype.card A) :=
    lt_of_not_ge (fun h₀ => h ⟨i,x,h₀⟩)
  apply lt_of_le_of_lt _ hh
  have hw : (∑ j ∈ T.charged W F r σ i k, R.sheet.labels.mass j) = ∑ y ∈ univ.filter P, w y := by
    rw [show w = observed R.sheet.labels labelVertex T.D (r i) from rfl,observed_sum]
    simp only [charged,mem_filter,mem_univ,true_and,P]
  rw [hw,sum_filter]
  apply sum_le_sum
  intro y _
  by_cases hp : P y
  · rw [ite_eq_left hp,ite_eq_left (hx _ hp)]
  rw [ite_eq_right hp]
  split
  · exact observed_nn _ _ _ _ _
  · exact le_rfl

theorem grid_exists [Nonempty E] (H : R.LocalTests) (U : R.Pins) (hr : ∀ i, 1 ≤ r i) :
    ∃ σ : Grid X E R.b, ¬ T.crowded W F r σ ∧
      ∀ i k, ∑ j ∈ T.charged W F r σ i k, R.sheet.labels.mass j <
        R.threshold (Fintype.card A) := by
  let _ := H.connected.nonempty
  have hm := (Fintype.card_pos (α := X)).trans_le (grid_bound (Fintype.card X))
  have : NeZero (gridSize (Fintype.card X)) := ⟨hm.ne'⟩
  have hh := (T.assignment_grid H U W F r hr).1
  by_cases hu : ∀ σ, T.crowded W F r σ
  · have he : univ.filter (T.crowded W F r) = univ :=
      filter_true_of_mem (fun σ _ => hu σ)
    unfold PrivateGrid.mass at hh
    rw [he,card_univ] at hh
    have hp : (0:ℝ) < Fintype.card (Grid X E R.b) := by exact_mod_cast Fintype.card_pos
    linarith
  obtain ⟨σ,hσ⟩ := not_forall.mp hu
  exact ⟨σ,hσ,T.label_mass W F r hσ⟩

end KiwiLean.R412.Routing.Scheme.Trial
