import KiwiLean.R412.ActualTours

/-!
# R412: the coordinate displayed on a local edge

Project the balancing distance vector onto the named cut, then
undo the affine shift and orientation. Strict interiority in the
nominal edge forces assignment to that very edge, without any
restriction on the size of its temporary prolongations.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme.Panel
open Adaptive Bump Perturbation

variable {X J I : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
  {c : B} (P : R.Panel c)
  [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
  (T : R.Trial) (H : R.LocalTests)

def display (p : P.Pick) (t : ℝ) (e : E) :=
  if h : ∃ f, P.S.name f = e then
    (P.oriented T H).toBase h.choose
      ((P.tree T H).project h.choose ((P.tree T H).onEdge p.val.1 t))
  else 0

theorem display_eq (p : P.Pick) (t : ℝ) (f : P.F) :
    P.display T H p t (P.S.name f) =
      (P.oriented T H).toBase f ((P.tree T H).project f ((P.tree T H).onEdge p.val.1 t)) := by
  have hh : ∃ g, P.S.name g = P.S.name f := ⟨f,rfl⟩
  rw [display,dite_eq_left hh,P.S.name.injective hh.choose_spec]

theorem display_self (p : P.Pick) (t : ℝ) :
    P.display T H p t (P.S.name p.val.1) = (P.oriented T H).toBase p.val.1 t := by
  rw [P.display_eq,SplitTree.project_onEdge]

theorem open_of_base (f : P.F) (t : ℝ)
    (h : (P.oriented T H).toBase f t ∈ Set.Ioo 0 (R.amp*T.length (P.S.name f))) :
    t ∈ Set.Ioo 0 ((P.tree T H).cost f) := by
  let M := P.margins T H
  change (if P.S.reverse f then (-1:ℝ) else 1) *
    (t - (M.left f + if P.S.reverse f then R.amp*T.length (P.S.name f) else 0)) ∈ _ at h
  change t ∈ Set.Ioo 0 (M.left f + R.amp*T.length (P.S.name f) + M.right f)
  cases hv : P.S.reverse f <;> simp only [hv,Bool.false_eq_true,ite_true,ite_false] at h <;>
    constructor <;> linarith [M.left_nn f,M.right_nn f,h.1,h.2]

theorem assigned_of_open {p : P.Pick} {t : ℝ} {e : E}
    (hi : P.display T H p t e ∈ Set.Ioo 0 (R.amp*T.length e)) : P.S.name p.val.1 = e := by
  by_cases hh : ∃ f, P.S.name f = e
  · obtain ⟨f,rfl⟩ := hh
    rw [P.display_eq] at hi
    exact congrArg P.S.name ((P.tree T H).on_edge_of_open (P.open_of_base T H f _ hi))
  rw [display,dite_eq_right hh] at hi
  exact hi.1.false.elim

end KiwiLean.R412.Routing.Scheme.Panel
