import KiwiLean.R412.CatalogueRoll
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 180000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Scheme
open Adaptive Adaptive.ExactLP Bump Bump.Exact Perturbation Perturbation.Exact PrivateGrid

variable {X J I : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
    [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
    [DecidableEq B] [de : DecidableEq E] [Fintype B]

namespace Catalogue

variable (C : R.Catalogue)
    {raw : E → X → ℚ} {u : X → Bool} (hr : ∀ e x, (raw e x:ℝ) = (R.ruler e).ρ x)
    (hu : ∀ x, u x = true ↔ R.aux x)
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {F : Interpolation R.graph Y} {T : Host Y E} (H : R.LocalTests)
    (G : R.sheet.Data F R.b) (U : R.sheet.Transport F T) (x : X)

variable [DecidableEq (R.sheet.Rows (m := R.sheet.size))]

include H G U hr hu

theorem roll_spec {w : R.RoundTape} {a : R.Rounded} (hs : C.roll raw u x w = some a) :
    a.report.charge ≤ Program.limit R ∧
    ∃ (A : R.Trial) (W : Series A.D (levels (Fintype.card X)) R.M),
      A.Explains a.report ∧ W.color = a.colors ∧ a.grid = w.2.2 ∧
        ¬ A.crowded W (C.jobs A H) C.radius a.grid := by
  unfold roll at hs
  obtain ⟨hw,hc,hg,he⟩ := ((C.menu raw u).run_iff R.tables
    (P := R.sheet.matrix R.sheet.indices) (o := univ.toList) (b := Tests.blockBits R.enc)
    (hm := Program.pos R x) (x := x) (u := w) (a := a)).mp hs
  have hp := C.generate_spec hr hu H G U x (s := a.report) (w := w.1)
  unfold generate at hp
  obtain ⟨hb,A,ha⟩ := hp hw
  have hv : ∀ y, y ∈ R.tables.vertices := fun _ => mem_toList.mpr (mem_univ _)
  obtain ⟨W,hW⟩ := paint_spec ha.metric hv hc
  refine ⟨hb,A,W,ha,hW,he,?_⟩
  intro hn
  have hx := (C.fails H ha W hu a.grid (raw := raw)).mpr hn
  rw [hW,he,hg] at hx
  contradiction

#print axioms roll_spec
end Catalogue
end KiwiLean.R412.Routing.Scheme
