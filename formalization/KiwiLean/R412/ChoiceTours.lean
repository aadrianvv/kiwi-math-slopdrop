import KiwiLean.R412.CrossTrip
import KiwiLean.R412.TrialBinOrder
import KiwiLean.R412.SchemeOrders

/-!
# R412: the accepted assignment grid supplies every required bin tour

The tours use the actual label bands and graph metric, uniformly
over all bins and all consistent choices of maximizing pairs, even
at ties. No prescribed tree, ancestor cost, or simultaneous upper
bound on the label density is required.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme.Catalogue
open Adaptive Bump Perturbation Markers

variable {X J I : Type*} {B L E : Type} [Fintype L] [Fintype B] [Fintype X]
  [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}
  {C : R.Catalogue} {T : R.Trial} {H : R.LocalTests}
  {W : Series T.D (levels (Fintype.card X)) R.M} {σ : Grid X E R.b}
  {D : C.Choice T H W σ} {Y : Temporary X E}

theorem Choice.Placed.tours (A : D.Placed Y) (ht : TreeList R.graph R.trees R.W)
    (h : ¬T.crowded W (C.jobs T H) C.radius σ) :
    R.Tours Y (Fintype.card C.Test) := by
  refine T.bin_order H ht Y (fun a : C.Test => C.edge a.1) C.radius C.radius_one
    (D.successful h) D.active (fun _ _ hh => (A.at_active hh).1) ?_ D.covers ?_
  · intro a x y hx hy he
    rw [(A.at_active hx).2,(A.at_active hy).2] at he
    exact ⟨hx,hy,he⟩
  intro i hi hw y hy
  exact A.clean hi hw (ht.anchor R.anchor R.radius _ hi) hy

theorem choose_tours [Nonempty E] (C : R.Catalogue) (T : R.Trial) (H : R.LocalTests)
    (ht : TreeList R.graph R.trees R.W) (U : R.Pins) (ha : ∃ u, R.aux u)
    (W : Series T.D (levels (Fintype.card X)) R.M) :
    ∃ (σ : Grid X E R.b) (D : C.Choice T H W σ), ∀ Y : Temporary X E, D.Placed Y →
      R.Tours Y (Fintype.card C.Test) ∧
        ∀ x y, R.graph.Adj x y → ∃ r, Y.Trip x y r ∧ r ≤ R.U := by
  obtain ⟨σ,hσ,_⟩ := T.grid_exists W (C.jobs T H) C.radius H U C.radius_one
  obtain ⟨D⟩ := C.choose_all T H W σ ha
  exact ⟨σ,D,fun _ A => ⟨A.tours ht hσ,fun _ _ h => A.edge h⟩⟩

end KiwiLean.R412.Routing.Scheme.Catalogue
