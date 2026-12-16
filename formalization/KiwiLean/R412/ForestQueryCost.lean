import KiwiLean.R412.ForestTableBits

/-!
# R412: the forest clock's bit budget at any realized restart

Use the actual matrix and computed static tables. The geometric
checks imply the base encoding bound, and the algorithm tests base
feasibility itself. No distortion witness or probability premise is
needed for the accounting.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Scheme
open Adaptive Adaptive.ExactLP Bump Bump.Exact Bump.Clock.ExactClock PrivateGrid

variable {X J I : Type*} {B L E : Type} [Fintype L] [Fintype X] [Fintype E]
    [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] (R : Scheme X J I B L E)
    [DecidableEq X]

abbrev coinKernel (x : X) (hm : 0 < R.M) (T : ℕ) :=
  RandomClock.kernel (R.sheet.matrix R.sheet.indices) univ.toList (Tests.blockBits R.enc)
    (R.sheet.coor R.sheet.indices) univ.toList (R.tables.kit R.M) x hm T

def tablePrecision := Tables.tableQueryBits (Fintype.card X) R.M R.N R.sheet.size
  R.tables.labels.labels.card R.tableBits R.sheet.size
  (StarPlan.allowance (Fintype.card E) (Fintype.card L)) (R.sheet.height R.sheet.size)
  (Tests.blockBits R.enc)

abbrev bill := countedDecision (R.sheet.matrix R.sheet.indices) univ.toList (Tests.blockBits R.enc)

variable {R} {x : X} {hm : 0 < R.M} {T j : ℕ}
    {s : Progress (Tower X R.M) R.sheet.size} {w : Fin j → Kit.Script X R.M R.N T}

theorem Checks.arithmetic (H : R.Checks) (hg : R.bill.1 = true)
    (hj : j < outer R.sheet.size (cutBound R.N (Fintype.card X)))
    (hw : let K := R.coinKernel x hm T
          evolve K.step K.start j w = some s) :
    (R.sheet.matrix R.sheet.indices).feasible s.x ∧
    (R.tables.kit R.M s.x).InputBits R.tablePrecision ∧
    ∀ u, R.bill.2 + (s.charge + (R.coinKernel x hm T).inspected s u) ≤
      lpInspections R.sheet.size (R.sheet.height R.sheet.size) (R.sheet.height R.sheet.size)
        (Tests.blockBits R.enc) (cutBound R.N (Fintype.card X)) := by
  let _ : Nonempty X := ⟨x⟩
  have ho : ∀ i : R.sheet.Rows (m := R.sheet.size), i ∈ univ.toList := by simp
  have he := (R.static_bits x).call (x := x) (hm := hm) (w := w) ho
    (R.sheet.boxed R.sheet.indices) (H.bits x) R.sheet.size_pos hg hj hw
  rw [length_toList,card_univ,R.sheet.rows_card] at he
  exact he

#print axioms Checks.arithmetic
end KiwiLean.R412.Routing.Scheme
