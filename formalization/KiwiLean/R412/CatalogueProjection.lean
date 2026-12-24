import KiwiLean.R412.CatalogueSignals
import KiwiLean.R412.TapeWitness

/-!
# R412: the solver really produces the required report

The LP witness occurs only in the proof. Each successful prefix
returns the point, the tower, the rational joint metric and all
initial scores for one common geometric trial. The terminal table
is not replaced by a metric of a different realization.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 500000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Scheme.Catalogue
open Adaptive Adaptive.ExactLP Bump Bump.Exact Perturbation Perturbation.Exact PrivateGrid

variable {X J I : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
    [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
    [DecidableEq B] [DecidableEq E] [DecidableEq X] (C : R.Catalogue)
    {raw : E → X → ℚ} {u : X → Bool} (hr : ∀ e x, (raw e x:ℝ) = (R.ruler e).ρ x)
    (hu : ∀ x, u x = true ↔ R.aux x)
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {F : Interpolation R.graph Y} {T : Host Y E} (H : R.LocalTests)
    (G : R.sheet.Data F R.b) (U : R.sheet.Transport F T) (x : X)

omit [Fintype L] [Fintype I] [Fintype J] [Nonempty I] [DecidableEq L]
    [Fintype E] [DecidableEq E] [DecidableEq B] in
private theorem promote {A I' ι E' L' : Type*} [Fintype ι] [DecidableEq ι] [Fintype E']
    {M m N t : ℕ} {n : E' → ℕ} (Z : Menu X I' E' A) (B : Tables X I' L' E' N m n)
    (l : ℕ) (P : System ι m) (o : List ι) (b : ℕ) (z : X) (hm : 0 < M)
    (w : RandomClock.Tape X M N m t)
    (h : ∀ s, RandomClock.solve P o b B.coor B.vertices (B.kit M) z hm t w = some s →
      ∃ r, s.found = some r)
    (hw : Z.generate B l P o b z hm w = none) :
    RandomClock.solve P o b B.coor B.vertices (B.kit M) z hm t w = none := by
  rw [← RandomClock.project_solveFull] at h ⊢
  unfold Menu.generate at hw
  generalize RandomClock.solveFull P o b B.coor B.vertices (B.kit M) z hm t w = q at *
  cases q with
  | none => rfl
  | some s =>
    obtain ⟨r,hz⟩ := h _ rfl
    change s.found.map Stage.tower = some r at hz
    obtain ⟨u,hu,_⟩ := Option.map_eq_some_iff.mp hz
    simp only [Option.bind,hu,Option.map_some,reduceCtorEq] at hw

variable [DecidableEq (R.sheet.Rows (m := R.sheet.size))]

def generate (raw : E → X → ℚ) (u : X → Bool) (x : X) (w : Program.Tape R) :=
  (C.menu raw u).generate R.tables (levels (Fintype.card X))
    (R.sheet.matrix R.sheet.indices) univ.toList (Tests.blockBits R.enc) x (Program.pos R x) w

include H G U in
theorem generate_half : prob (fun w => C.generate raw u x w = none) ≤ 1/2 := by
  let _ : Nonempty X := ⟨x⟩
  have hs := Program.supplies H G x
  unfold SuppliesKit at hs
  have hb := H.toChecks.bits x
  have hd := R.sheet.size_pos
  have hn := Fintype.card_pos (α := X)
  have ho : ∀ i : R.sheet.Rows (m := R.sheet.size), i ∈ univ.toList := by simp
  obtain ⟨v,hv,hbase⟩ := U.witness G
  have ep : R.tables.coor = R.sheet.coor R.sheet.indices := rfl
  have ev : R.tables.vertices = univ.toList := rfl
  rw [← ep,← ev] at hs
  rw [← ep] at hv
  have hh := hs.half ho (R.sheet.boxed R.sheet.indices) hb hbase hv hd
    (ScaleTable.depth_pos R.b hn) (ScaleTable.cardinal R.b) x (Program.pos R x)
    (le_refl (Program.steps R))
  refine le_trans (prob_mono ?_) (rejection_ratio _ hh).2
  intro w hw
  refine promote (C.menu raw u) R.tables (levels (Fintype.card X))
    (R.sheet.matrix R.sheet.indices) univ.toList (Tests.blockBits R.enc)
    x (Program.pos R x) (t := Program.steps R) w ?_ hw
  intro s ht
  obtain ⟨_,_,_,q,hq,_⟩ := hs.solved ho
    (R.sheet.boxed R.sheet.indices) hb hbase hv hd
    (x := x) (hm := Program.pos R x) (T := Program.steps R) (u := w) ht
  exact ⟨q,hq⟩

#print axioms generate_half
end KiwiLean.R412.Routing.Scheme.Catalogue
