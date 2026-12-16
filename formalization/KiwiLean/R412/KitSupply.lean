import KiwiLean.R412.ForestKit
import KiwiLean.R412.ClockKernel

/-!
# R412: the adaptive solver's input condition for the actual matrix

This bridges the geometric witness and the rational input of the
tape-driven solver for *every* feasible iterate. The supplied
relation is the exact layer alignment required for the final
density and placement bounds, not merely a generic clock invariant.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Bump.Exact

variable {X J I : Type*} {B L E : Type} [Fintype L] [Fintype X] [Fintype E]
  [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}
  [DecidableEq X] (H : R.LocalTests)

variable (R) in
def SuppliesKit :=
  RandomClock.Supplies (R.sheet.matrix R.sheet.indices).feasible (R.sheet.coor R.sheet.indices)
    univ.toList (R.tables.kit R.M) (R.sheet.Aligned R.sheet.indices R.aux R.b)

include H

theorem LocalTests.supplies {p : Point R.sheet.size → History X R.M}
    (hp : R.sheet.Implements R.sheet.indices R.aux R.b p) : R.SuppliesKit := by
  intro y hy
  obtain ⟨C,O,_⟩ := hp y hy
  obtain ⟨x⟩ := H.connected.nonempty
  obtain ⟨C',O'⟩ := O.align (H.toChecks.schedule x) hy
  exact ⟨C',H.tables_match.models O',O'.input,O'.coor,O'.vertices,O'.values,O'⟩

theorem Solved.supplies (sol : R.Solved) : R.SuppliesKit := by
  obtain ⟨p,hp⟩ := sol.1
  exact H.supplies hp

end KiwiLean.R412.Routing.Scheme
