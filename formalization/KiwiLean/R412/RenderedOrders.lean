import KiwiLean.R412.PrintedProgram
import KiwiLean.R412.Rendered
import KiwiLean.R412.CatalogueTemporary

/-!
# R412: the static linkage supplies the printing tables

The numerical bin radius on the accepted tape is the geometric
radius of the very trial it represents. Neither an exact partition
oracle nor a geometric course order is an extra input.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 650000
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme.Catalogue.Junctions
open Adaptive Bump Perturbation Perturbation.Exact

variable {X J I : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
  {C : R.Catalogue} {N : C.Junctions}
  {P : ∀ e, N.Road e} {Z : E → Course X}
  {Y F A : Type*} {K : Diagram Y F}
  [DecidableEq B] [Fintype B] [DecidableEq E]

namespace Sockets

def blueprint (S : Sockets P K A) (n : ℕ) (o : List E) (r : List C.Pick) :
    Blueprint X E C.Pick F A where
  port := N.flags
  name := name
  picks := r
  left e := (R.ruler e).left
  right e := (R.ruler e).right
  closed e := (P e).internal
  edges := o
  piece := S.piece
  src := S.vertex ∘ K.src
  dst := S.vertex ∘ K.dst
  d := R.graph.dist
  size := n

variable [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
  {T : R.Trial} {s : R.Rounded} (hs : T.Explains s.report)

def width (s : R.Rounded) : ℚ := 10*(R.b:ℚ)^2*s.report.S.amp*(ampScale R.Δ R.M)

include hs in
omit [DecidableEq B] [Fintype B] [DecidableEq E] in
theorem width_eq : (width (R := R) s:ℝ) = R.U := by
  rw [width,Rat.cast_mul,Rat.cast_mul,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow,
    Rat.cast_natCast,hs.reads.amp,ampScale_eq]
  rfl

theorem orders_eq (S : Sockets P K A) (n : ℕ) (o : List E) (r : List C.Pick)
    (raw : E → X → ℚ) (u : X → Bool) (s : R.Rounded) (e : E) :
    (S.blueprint n o r).orders (C.menu raw u) R.tables s e =
      (Lane.ofDisplay (s.display N.flags name r) R.tables.vertices (width (R := R) s) e
        (R.ruler e).left (R.ruler e).right (P e).internal).greedy R.graph.dist := rfl

#print axioms width_eq
#print axioms orders_eq
end Sockets
end KiwiLean.R412.Routing.Scheme.Catalogue.Junctions
