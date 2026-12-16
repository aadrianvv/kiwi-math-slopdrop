import KiwiLean.R412.GuardRound
import KiwiLean.R412.CatalogueRoll

/-!
# R412: the guard gives the uniform bound on all compiled guesses

There is no connectedness, local-test, Pins, geometry or LP hypothesis
in retry. The static cut presentations and disjoint edge names come
from the catalogue type itself.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 650000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Scheme.Catalogue
open Adaptive Adaptive.ExactLP Bump Bump.Exact Perturbation Perturbation.Exact PrivateGrid

variable {X J I : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
    [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
    [DecidableEq B] [DecidableEq E] [Fintype B] (C : R.Catalogue)
    [DecidableEq (R.sheet.Rows (m := R.sheet.size))]
    (raw : E → X → ℚ) (u : X → Bool) (x : X)

def guard (w : R.RoundTape) :=
  (C.menu raw u).guarded R.tables (R.sheet.matrix R.sheet.indices) univ.toList
    (Tests.blockBits R.enc) x (univ.filter fun y => u y = true) (Program.pos R x) w

theorem retry [Nonempty E] :
    let bad := fun w => C.guard raw u x w = none
    prob bad ≤ 7/8 ∧ ∃ c : ℝ, HasSum (rejectPrefix bad) c ∧ c ≤ 8 := by
  let _ : Nonempty X := ⟨x⟩
  have hn := Fintype.card_pos (α := X)
  let _ : NeZero (gridSize (Fintype.card X)) := ⟨(hn.trans_le (grid_bound _)).ne'⟩
  have hv : ∀ y, y ∈ R.tables.vertices := fun _ => mem_toList.mpr (mem_univ _)
  have he (i : C.Test) : ((C.menu raw u).names i).Legal :=
    ⟨(C.panel i.1.1).S.name.injective,⟨(C.panel i.1.1).S.cut,rfl,rfl,rfl⟩,i.1.2.property⟩
  unfold guard
  exact (C.menu raw u).guarded_retry R.tables (R.sheet.matrix R.sheet.indices) univ.toList
    (Tests.blockBits R.enc) x (univ.filter fun y => u y = true)
    (j := R.k) (k := gridSize (Fintype.card X)) (l := levels (Fintype.card X))
    (T := Program.steps R) (t := 2*(levels (Fintype.card X)+4))
    he hv (Program.pos R x) (ScaleTable.depth_pos R.b hn) (ScaleTable.cardinal R.b)
    le_rfl le_rfl

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {F : Interpolation R.graph Y} {T : Host Y E} (H : R.LocalTests)
    (G : R.sheet.Data F R.b) (U : R.sheet.Transport F T)

include H G U in
omit [Fintype B] in
theorem generate_guard (w : Program.Tape R) :
    (C.menu raw u).tryGenerate R.tables (R.sheet.matrix R.sheet.indices) univ.toList
      (Tests.blockBits R.enc) x (levels (Fintype.card X)) (Program.pos R x) w =
    (C.generate raw u x w).map some := by
  let _ : Nonempty X := ⟨x⟩
  have hp := Program.supplies H G x
  unfold SuppliesKit at hp
  have hb := H.toChecks.bits x
  have hd := R.sheet.size_pos
  have ho : ∀ i : R.sheet.Rows (m := R.sheet.size), i ∈ univ.toList := by simp
  obtain ⟨v,hv,hbase⟩ := U.witness G
  have ep : R.tables.coor = R.sheet.coor R.sheet.indices := rfl
  have ev : R.tables.vertices = univ.toList := rfl
  rw [← ep,← ev] at hp
  rw [← ep] at hv
  unfold generate
  refine (C.menu raw u).tryGenerate_eq R.tables (R.sheet.matrix R.sheet.indices) univ.toList
    (Tests.blockBits R.enc) x (Program.pos R x) w
    (hp.guarded_eq ho (R.sheet.boxed R.sheet.indices) hb hbase hv hd _ _ _) ?_
  intro p h
  obtain ⟨_,_,_,q,hq,_⟩ := hp.solved_full ho
    (R.sheet.boxed R.sheet.indices) hb hbase hv hd (x := x) (hm := Program.pos R x)
    (T := Program.steps R) (u := w) h
  exact ⟨q,hq⟩

#print axioms retry
#print axioms generate_guard
end KiwiLean.R412.Routing.Scheme.Catalogue
