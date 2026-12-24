import KiwiLean.R412.InternalTraversal
import KiwiLean.R412.PendantTraversal
import KiwiLean.R412.Binning

/-!
# R412: the input to the host course constructor

An internal edge has two nominal ports and its projected path.
A terminal edge has just its initial port. The only post-draw
checks here are that all positions are nonnegative and no internal
edge exceeds its nominal length. The incidence sets are unchanged.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme.Catalogue.Junctions
open Adaptive Bump Perturbation

variable {X J I : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
  {C : R.Catalogue} (N : C.Junctions) (e : E)

structure Road where
  internal : Bool
  start : N.onPort e (R.ruler e).left
  bridge : internal = true → N.Passage e ∧ (R.ruler e).left ≠ (R.ruler e).right
  ports : ∀ x, N.onPort e x → x = (R.ruler e).left ∨ internal = true ∧ x = (R.ruler e).right

variable [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
  {T : R.Trial} {H : R.LocalTests} {W : Series T.D (levels (Fintype.card X)) R.M}
  {σ : Grid X E R.b} (D : C.Choice T H W σ)

def occupied := univ.filter ((N.table D).onEdge e)

theorem mem_occupied (x : X) : x ∈ N.occupied e D ↔ (N.table D).onEdge e x := by
  simp [occupied]

namespace Road

variable {N e} (P : N.Road e)

structure Fits (P : N.Road e) (D : C.Choice T H W σ) : Prop where
  nn : ∀ x, (N.table D).onEdge e x → 0 ≤ (N.table D).pos e x
  upper : P.internal = true → ∀ x, (N.table D).onEdge e x →
    (N.table D).pos e x ≤ (N.table D).length e

include P in
theorem start_zero : (N.table D).pos e (R.ruler e).left = 0 := by
  rw [(N.port D P.start).2,T.origin,mul_zero]

theorem finish_nominal (h : P.internal = true) :
    (N.table D).pos e (R.ruler e).right = (N.table D).length e :=
  (N.port D (P.bridge h).1.2.1).2

theorem terminal (h : P.internal ≠ true) : (N.table D).Pendant e := by
  intro x f he hx hf
  by_cases hh : ∃ g, N.onPort g x
  · have hp : N.onPort e x := by
      change (if ∃ g, N.onPort g x then N.onPort e x else C.edge (D.pick x) = e) at hx
      rwa [ite_eq_left hh] at hx
    rw [(P.ports x hp).resolve_right (fun hs => h hs.1)]
    exact P.start_zero D
  exact (he (((N.single D hh _).1.mp hx).symm.trans ((N.single D hh _).1.mp hf))).elim

variable {D}

def ends (h : P.Fits D) : Course.Ends (N.occupied e D) ((N.table D).pos e) where
  left x := x = (R.ruler e).left
  right x := P.internal = true ∧ x = (R.ruler e).right
  first x _ hx y hy := by
    rw [hx,P.start_zero D]
    exact h.nn y ((N.mem_occupied e D _).mp hy)
  last x _ hx y hy := by
    rw [hx.2,P.finish_nominal D hx.1]
    exact h.upper hx.1 y ((N.mem_occupied e D _).mp hy)
  unique_left _ _ hx _ _ hy := hx.trans hy.symm
  unique_right _ _ hx _ _ hy := hx.2.trans hy.2.symm
  disjoint _ _ hx hy := (P.bridge hy.1).2 (hx.symm.trans hy.2)

end Road
end KiwiLean.R412.Routing.Scheme.Catalogue.Junctions
