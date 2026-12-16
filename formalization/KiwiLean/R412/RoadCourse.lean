import KiwiLean.R412.RoadTable

/-!
# R412: the ordered courses, including empty interior spans

Choose the grid order on every occupied base edge. The two
prescribed junctions of an internal edge are singleton boundary
groups, even at zero length. Traversal is derived by the two
different arguments for internal and pendant edges.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme.Catalogue.Junctions.Road
open Adaptive Bump Perturbation

variable {X J I : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
  {C : R.Catalogue} {N : C.Junctions} {e : E}
  [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
  {T : R.Trial} {H : R.LocalTests} {W : Series T.D (levels (Fintype.card X)) R.M}
  {σ : Grid X E R.b} {D : C.Choice T H W σ} {P : N.Road e}

namespace Fits

variable (h : P.Fits D)

abbrev course := (P.ends h).course R.U

theorem mem (x : X) : x ∈ h.course.order ↔ (N.table D).onEdge e x :=
  ((P.ends h).member R.U).trans (N.mem_occupied e D _)

theorem nodup : h.course.order.Nodup := (P.ends h).nodup R.U

theorem start :
    0 < h.course.n ∧ h.course.group 0 = [(R.ruler e).left] :=
  (P.ends h).left_boundary R.U
    ((N.mem_occupied e D _).mpr (N.port D P.start).1) rfl

theorem finish (hP : P.internal = true) :
    ∃ i, i+1 = h.course.n ∧ h.course.group i = [(R.ruler e).right] :=
  (P.ends h).right_boundary R.U
    ((N.mem_occupied e D _).mpr (N.port D (P.bridge hP).1.2.1).1) ⟨hP,rfl⟩

def binned : h.course.Binned R.U := by
  have hp := T.O.pos
  have ha := T.amp_pos W
  have ht := zero_lt_one.trans_le H.T_large.1
  exact (P.ends h).binned R.U (by unfold Scheme.U; positivity)
    (fun x hx => h.nn _ ((N.mem_occupied e D x).mp hx))

theorem traversal [Fintype B] (a : N.Ready D) (U : R.Pins) (K : R.Collars) :
    Nonempty (h.course.Traversal R.U) := by
  by_cases hp : P.internal = true
  · exact (P.bridge hp).1.traversal a.placed.toCompatible U K h.course h.mem
      (fun _ _ => rfl) (fun x hx => h.nn _ ((h.mem x).mp hx))
      (fun x hx => h.upper hp _ ((h.mem x).mp hx))
  exact (P.terminal D hp).traversal H.connected (fun _ _ he => a.placed.edge he)
    h.course h.mem (fun _ _ => rfl) (fun x hx => h.nn _ ((h.mem x).mp hx))

end Fits

variable (A : ∀ e, N.Road e) (h : ∀ e, (A e).Fits D)

theorem copies : (N.table D).Copies (fun e => (h e).course) :=
  fun e x hx => ⟨((h e).mem x).mpr hx,rfl⟩

end KiwiLean.R412.Routing.Scheme.Catalogue.Junctions.Road
