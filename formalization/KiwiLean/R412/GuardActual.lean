import KiwiLean.R412.GuardCatalogue
import KiwiLean.R412.GuardPermit

/-!
# R412: the guard can never discard a true guess

The equality is pointwise in the entire supply of random bits,
including internal and external partition failures and any grid
rejection. It is not a high-probability guarantee.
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
    {raw : E → X → ℚ} {u : X → Bool} (hr : ∀ e x, (raw e x:ℝ) = (R.ruler e).ρ x)
    (hu : ∀ x, u x = true ↔ R.aux x)
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {F : Interpolation R.graph Y} {T : Host Y E} (H : R.LocalTests)
    (G : R.sheet.Data F R.b) (U : R.sheet.Transport F T) (x : X)

include hr hu H G U in
theorem guard_eq (hp : R.Pins) (w : R.RoundTape) :
    C.guard raw u x w = (C.roll raw u x w).map some := by
  have ha : (univ.filter fun y => u y = true) = R.auxiliary := by
    ext z
    simp [auxiliary,hu]
  have hv : ∀ y, y ∈ R.tables.vertices := fun _ => mem_toList.mpr (mem_univ _)
  rw [guard,ha,roll]
  refine (C.menu raw u).guarded_eq R.tables (R.sheet.matrix R.sheet.indices) univ.toList
    (Tests.blockBits R.enc) x R.auxiliary (Program.pos R x) hv w
    (C.generate_guard raw u x H G U w.1) ?_
  intro s hs
  obtain ⟨_,A,hA⟩ := C.generate_spec hr hu H G U x (w := w.1) (s := s) hs
  refine ⟨A.D,hA.metric,fun W => ?_⟩
  apply (C.menu raw u).tryGrid_eq R.tables R.auxiliary s (C.extra_eq hu)
    (C.permit (raw := raw) (u := u) H hA)
  exact fun i x y => hA.unshielded H W hp (C.panel i.1.1) i.1.2 _ w.2.2 x y

#print axioms guard_eq
end KiwiLean.R412.Routing.Scheme.Catalogue
