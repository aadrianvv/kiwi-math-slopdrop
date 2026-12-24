import KiwiLean.R412.StarPanel

/-!
# R412: the exposed reader for every permanent assignment name

The cuts and leaf labels are static. Only the costs, extension
margins and affine shifts are evaluated at the accepted point.
The resulting assignment is exactly a job of the simultaneous
weighted grid theorem.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme.Panel
open Adaptive Perturbation

variable {X J I E : Type*} {B L : Type} [Fintype X] [Fintype J] [Fintype I] [Nonempty I]
  [Fintype E] [Fintype L] [DecidableEq L] {R : Scheme X J I B L E}
  {c : B} (P : R.Panel c) (T : R.Trial) (H : R.LocalTests)

def margins : P.S.Margins where
  left f := if P.back f then T.extra (P.S.name f) else 0
  right f := if P.front f then T.extra (P.S.name f) else 0
  left_nn f := by split; exact T.extra_nn H _; exact le_rfl
  right_nn f := by split; exact T.extra_nn H _; exact le_rfl
  pinned l hl g hg e he f := by
    have hh := P.pin l hl g hg e he f
    by_cases h : P.S.cut.side f (P.S.cut.u e) = true
    · rw [ite_eq_left h] at hh ⊢
      simp [hh]
    rw [ite_eq_right h] at hh ⊢
    simp [hh]

abbrev tree := P.S.extended T R.amp (P.margins T H) H (Trial.positive_amp H).le

abbrev fields (W : Series T.D (levels (Fintype.card X)) R.M) :=
  P.S.fields T (P.margins T H) W

def job (j : P.Pick) : T.Job where
  V := P.V
  F := P.F
  K := P.K
  Q := P.tree T H
  P := P.S.channel T R.amp (P.margins T H)
  c := c
  gates := P.S.gates T H R.amp (P.margins T H) (Trial.positive_amp H)
  o := P.o
  leaf := P.leaf
  root := P.root
  spans := P.spans
  g := j.val.1
  a := j.val.2.1
  b := j.val.2.2
  sep := j.property

theorem terminal {f : P.F} (hf : P.front f = true) :
    T.longer ≤ (P.tree T H).cost f := by
  change _ ≤ (P.margins T H).left f + R.amp*T.length (P.S.name f) + (P.margins T H).right f
  have hh : (P.margins T H).right f = T.longer - R.amp*T.length (P.S.name f) :=
    ite_eq_left hf
  linarith [(P.margins T H).left_nn f]

end KiwiLean.R412.Routing.Scheme.Panel
