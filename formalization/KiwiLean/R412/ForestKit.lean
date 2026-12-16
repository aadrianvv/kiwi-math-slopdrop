import KiwiLean.R412.RationalKit
import KiwiLean.R412.ForestGeometry

/-!
# R412: actual input tables from an augmented forest scheme

Separate the finite preprocessing data from the rational solver.
In particular, the static flags compare the original rulers,
not any of the LP iterates. This is a semantic constructor for
the finite input; the map from the table and a point to a kit
is executable.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump

variable {X J I : Type*} {B L E : Type} [Fintype L] [Fintype X] [Fintype E]
  [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}
open Bump.Exact

variable (R)

def rationalLabels : Weights (J × I × X) X where
  labels := R.sheet.labels.labels
  mass _ := 1/Fintype.card I
  points := R.sheet.labels.points

omit [Fintype E] in
theorem labels_eq : R.rationalLabels.Models R.sheet.labels := by
  refine ⟨rfl,?_,rfl⟩
  intro i
  change ((1/(Fintype.card I:ℚ):ℚ):ℝ) = 1/Fintype.card I
  push_cast
  rfl

def tables : Tables X (J × I × X) L E R.N R.sheet.size R.steps where
  coor := R.sheet.coor R.sheet.indices
  vertices := univ.toList
  labels := R.rationalLabels
  K := R.sheet.K
  b := R.b
  scale := R.sheet.scale
  support := R.support
  board := ⟨R.atlas.choices,R.sheet.parts,
    fun x z p => decide (R.aux z ∨ Tables.gap R.sheet (R.sheet.parts x z p))⟩
  left e := (R.ruler e).left
  site e := (R.ruler e).site
  norm _ := 1000000*R.Δ
  columns := R.sheet.axes R.sheet.indices

variable {R} (H : R.LocalTests)

include H

theorem LocalTests.tables_match : R.tables.Matches R.sheet.indices R.aux R.b := by
  refine ⟨rfl,rfl,R.labels_eq,rfl,?_,rfl,rfl,rfl,rfl,?_,fun _ => rfl,fun _ => rfl,
    ?_,fun _ _ => rfl⟩
  · simp [tables]
  · intro x z p
    exact decide_eq_true_iff
  intro e
  change ((1000000*(R.Δ:ℚ):ℚ):ℝ) = (R.ruler e).norm
  rw [H.norm]
  push_cast
  rfl

theorem LocalTests.kit [DecidableEq X] {y : Point R.sheet.size} {C : Clock X (J × I × X) R.M R.N R.sheet.size}
    (O : R.sheet.Aligned R.sheet.indices R.aux R.b y C) :
    (R.tables.kit R.M y).Models C := H.tables_match.models O

end KiwiLean.R412.Routing.Scheme
