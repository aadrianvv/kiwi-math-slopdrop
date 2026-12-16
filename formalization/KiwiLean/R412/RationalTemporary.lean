import KiwiLean.R412.RationalPositions
import KiwiLean.R412.EdgeWindows

/-!
# R412: the temporary incidence and coordinate table

The table uses the selected base name only at nonjunctions. At
junctions it displays the nominal score on all ports, as opposed
to showing only the one selected edge. This preserves coincidences.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Perturbation.Exact
open Routing

structure Display (X E : Type*) where
  onEdge : E → X → Bool
  pos : E → X → ℚ
  length : E → ℚ

structure Display.Depicts {X E : Type*} (Z : Display X E) (Y : Temporary X E) : Prop where
  membership : ∀ e x, Z.onEdge e x = true ↔ Y.onEdge e x
  position : ∀ e x, (Z.pos e x:ℝ) = Y.pos e x
  length : ∀ e, (Z.length e:ℝ) = Y.length e

namespace Accepted

variable {X A E : Type*} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    {l M m k : ℕ} (s : Accepted X E M m l k) (port : E → X → Bool)
    (name : A → Name X E) (r : List A)

def display : Display X E where
  onEdge e x :=
    if ∃ g, port g x = true then port e x else
    match s.locate port name x r with
    | some (p,_) => decide ((name p).base (name p).g = e)
    | none => false
  pos e x :=
    if ∃ g, port g x = true then s.report.S.amp*s.report.S.score e x else
    match s.locate port name x r with
    | some (p,t) => (name p).global s.report.S t
    | none => 0
  length e := s.report.S.amp*s.report.S.length e

lemma member {x : X} {p : A} {t : ℚ} (h : s.locate port name x r = some (p,t)) (e : E) :
    (s.display port name r).onEdge e x = true ↔
      (if ∃ g, port g x = true then port e x = true else (name p).base (name p).g = e) := by
  simp only [display,h]
  split <;> simp

lemma coord {x : X} {p : A} {t : ℚ} (h : s.locate port name x r = some (p,t)) (e : E) :
    (s.display port name r).pos e x =
      if ∃ g, port g x = true then s.report.S.amp*s.report.S.score e x else
        (name p).global s.report.S t := by
  simp only [display,h]

#print axioms member
#print axioms coord
end Accepted
end KiwiLean.R412.Perturbation.Exact
