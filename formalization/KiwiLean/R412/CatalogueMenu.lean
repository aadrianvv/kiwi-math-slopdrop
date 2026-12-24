import KiwiLean.R412.RationalRound
import KiwiLean.R412.Catalogue
import KiwiLean.R412.ForestKit

/-!
# R412: the static grid input is computed from the named catalogue

The finite edge and leaf names, cuts, tag predicates, extension flags,
support and coarse projections are the only extra data. No quantity
depending on a draw or an LP point occurs in the menu.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000
open Finset
namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Perturbation Perturbation.Exact

variable {X J I : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
    [DecidableEq B]

abbrev Panel.nameQ {c : B} (P : R.Panel c) (a : P.Pick) : Perturbation.Exact.Name X E where
  V := P.V
  F := P.F
  K := P.K
  side := P.S.cut.side
  u := P.S.cut.u
  v := P.S.cut.v
  base := P.S.name
  reverse := P.S.reverse
  back := P.back
  front := P.front
  root := P.o
  leaf := P.leaf
  tag x := decide (R.atlas.tag x = c)
  g := a.val.1
  a := a.val.2.1
  b := a.val.2.2

variable [Fintype X] [DecidableEq X] [DecidableEq E]

def frozen (R : Scheme X J I B L E) (raw : E → X → ℚ) (u : X → Bool) (e : E) :=
  univ.filter fun x => u x = true ∨ x ∉ R.support e ∨
    ∃ l, R.atlas.graph.src l = R.atlas.tag x ∧ e ≠ R.plan.long l ∧
      10000*(R.D:ℚ) ≤ |raw (R.plan.long l) x - raw (R.plan.long l) (R.atlas.gate l)|

namespace Catalogue

variable (C : R.Catalogue) (raw : E → X → ℚ) (u : X → Bool)

def menu : Menu X (J×I×X) E C.Test where
  names a := (C.panel a.1.1).nameQ a.1.2
  width a := 2^a.2.val
  label i := i.2.2
  raw := raw
  forbidden := R.frozen raw u
  D := R.D
  Δ := R.Δ
  extras := (univ.filter fun x => u x = true).card

variable [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
    {raw u} (hr : ∀ e x, (raw e x:ℝ) = (R.ruler e).ρ x) (hu : ∀ x, u x = true ↔ R.aux x)

omit [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] in
theorem width_eq (a : C.Test) :
    ((C.menu raw u).width a:ℝ) = C.radius a := by
  simp [menu,radius]

include hu

omit [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] [Fintype E] in
theorem extra_eq : (C.menu raw u).extras = R.auxiliary.card := by
  apply congrArg Finset.card
  ext x
  simp [auxiliary,hu]

include hr in
omit [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] [Fintype E] in
theorem forbidden_eq : (C.menu raw u).forbidden = R.forbidden := by
  have he (l : L) (x : X) : 10000*(R.D:ℚ) ≤
      |raw (R.plan.long l) x - raw (R.plan.long l) (R.atlas.gate l)| ↔ R.remote l x := by
    simp only [remote,← hr]
    exact_mod_cast Iff.rfl
  funext e
  ext x
  simp only [menu,frozen,mem_filter,mem_univ,true_and,hu,he,R.mem_forbidden]

#print axioms forbidden_eq
end Catalogue
end KiwiLean.R412.Routing.Scheme
