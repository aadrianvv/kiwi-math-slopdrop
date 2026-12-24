import KiwiLean.R412.CatalogueExecution
import KiwiLean.R412.CatalogueAccept
import KiwiLean.R412.RoundSuccess

/-!
# R412: the simultaneous *computed* grid on an actual forest input

The three draws share a single tape. This specializes the rational
program, including its executable rejection test, to the given
catalogue and sheet. No probability or concentration estimate is a
hypothesis. Correctness is conditional on the explicit geometry and
the input correspondence in the statement.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 280000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Scheme
open Adaptive Adaptive.ExactLP Bump Bump.Exact Perturbation Perturbation.Exact PrivateGrid

variable {X J I : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
    [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
    [DecidableEq B] [de : DecidableEq E] [Fintype B]

variable (R) in
abbrev RoundTape := Supply X E R.M R.N R.sheet.size (levels (Fintype.card X))
  (gridSize (Fintype.card X)) (Program.steps R) (2*(levels (Fintype.card X)+4))

variable (R) in
abbrev Rounded := Accepted X E R.M R.sheet.size (levels (Fintype.card X))
  (gridSize (Fintype.card X))

namespace Catalogue

variable (C : R.Catalogue)
    {raw : E → X → ℚ} {u : X → Bool} (hr : ∀ e x, (raw e x:ℝ) = (R.ruler e).ρ x)
    (hu : ∀ x, u x = true ↔ R.aux x)
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {F : Interpolation R.graph Y} {T : Host Y E} (H : R.LocalTests)
    (G : R.sheet.Data F R.b) (U : R.sheet.Transport F T) (x : X)

include H hu in
private theorem fresh_half [Nonempty E] [NeZero (gridSize (Fintype.card X))] (hp : R.Pins)
    {s : R.Output} {A : R.Trial} (ha : A.Explains s)
    (W : Series A.D (levels (Fintype.card X)) R.M) :
    prob (fun σ : Grid X E R.b => (C.menu raw u).fails R.tables s W.color σ = true) ≤ 1/2 := by
  cases Subsingleton.elim (fun a b : E => Classical.propDecidable (a = b)) de
  have he : (fun σ : Grid X E R.b => (C.menu raw u).fails R.tables s W.color σ = true) =
      A.crowded W (C.jobs A H) C.radius := funext (fun σ => propext (C.fails H ha W hu σ))
  rw [he]
  exact (rejection_ratio _ (A.assignment_grid H hp W (C.jobs A H) C.radius C.radius_one).1).2

variable [DecidableEq (R.sheet.Rows (m := R.sheet.size))]

def roll (raw : E → X → ℚ) (u : X → Bool) (x : X) (w : R.RoundTape) : Option R.Rounded :=
  (C.menu raw u).run R.tables (R.sheet.matrix R.sheet.indices) univ.toList
    (Tests.blockBits R.enc) x (Program.pos R x) w

include H G U hr hu

omit [Fintype B] in
private theorem promote_report {w : Program.Tape R} {s : R.Output}
    (hs : C.generate raw u x w = some s) : ∃ A : R.Trial, A.Explains s :=
  (C.generate_spec hr hu H G U x hs).2

theorem roll_success [Nonempty E] (hp : R.Pins) :
    let bad := fun w => C.roll raw u x w = none
    prob bad ≤ 7/8 ∧ ∃ c : ℝ, HasSum (rejectPrefix bad) c ∧ c ≤ 8 := by
  let _ : Nonempty X := ⟨x⟩
  have hn := Fintype.card_pos (α := X)
  let _ : NeZero (gridSize (Fintype.card X)) := ⟨(hn.trans_le (grid_bound _)).ne'⟩
  have hv : ∀ y, y ∈ R.tables.vertices := fun _ => mem_toList.mpr (mem_univ _)
  have hh := C.generate_half H G U x (raw := raw) (u := u)
  unfold generate at hh
  unfold roll
  let ht : 2*(levels (Fintype.card X)+4) ≤ 2*(levels (Fintype.card X)+4) := le_rfl
  refine (C.menu raw u).success R.tables (j := R.k) (hm := Program.pos R x)
    (k := gridSize (Fintype.card X)) (l := levels (Fintype.card X))
    (P := R.sheet.matrix R.sheet.indices) (o := univ.toList) (b := Tests.blockBits R.enc)
    (T := Program.steps R) (t := 2*(levels (Fintype.card X)+4)) (x := x)
    hv (ScaleTable.depth_pos R.b hn) (ScaleTable.cardinal R.b) ht hh ?_
  intro w s hs
  have hg := C.promote_report hr hu H G U x (s := s) (w := w)
  unfold generate at hg
  obtain ⟨A,ha⟩ := hg hs
  exact ⟨A.D,ha.metric,C.fresh_half (raw := raw) (s := s) hu H hp ha⟩

#print axioms roll_success
end Catalogue
end KiwiLean.R412.Routing.Scheme
