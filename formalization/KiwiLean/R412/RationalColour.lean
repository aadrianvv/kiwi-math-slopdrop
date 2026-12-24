import KiwiLean.R412.RationalRanges
import KiwiLean.R412.ProjectedLoad
import KiwiLean.R412.LoadedNet

/-!
# R412: observed thresholds over the rationals

Given finite rational weights, compute each signed directional
profile on the exact supported labels. Empty intersections use
the same anchor convention as in the real volume argument.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset

namespace KiwiLean.R412.Bump.Exact
open Threshold Shifts.Exact

namespace Weights

variable {X I : Type*} (B : Weights I X)

def onEdge [DecidableEq X] (S : Finset X) : Weights I X where
  labels := B.labels
  mass := B.mass
  points i := B.points i ∩ S

def marking (z : X) (f : X → ℚ) : Marking I ℚ where
  labels := B.labels
  mass := B.mass
  lo i := lowQ z (B.points i) f
  hi i := highQ z (B.points i) f

def colour (z : X) (f : X → ℚ) (s ε K : ℚ) (x : X) : ℚ :=
  (B.marking z f).beta s ε K (f x)

variable {B} {A : Family I X} (H : B.Models A) {f : X → ℚ} {g : X → ℝ}

include H

theorem Models.onEdge [DecidableEq X] (S : Finset X) :
    (B.onEdge S).Models (A.onSupport S) := by
  refine ⟨H.labels,H.mass,?_⟩
  ext i x
  simp [Weights.onEdge,Family.onSupport,H.points]

theorem Models.marking_eq (z : X) (hf : ∀ a, (f a:ℝ) = g a) :
    (B.marking z f).asReal = A.marking z g := by
  simp only [Weights.marking,Marking.asReal,Family.marking,H.labels,H.mass,H.points,
    low_cast hf,high_cast hf]

theorem Models.colour_eq (z : X) (hf : ∀ a, (f a:ℝ) = g a) (s ε K : ℚ) (x : X) :
    (B.colour z f s ε K x:ℝ) = A.dyed z g s ε K x := by
  simp only [colour,Family.dyed,Function.comp_apply,Marking.beta,Marking.profile_cast,
    H.marking_eq z hf,hf]
  push_cast
  rfl

end Weights
end KiwiLean.R412.Bump.Exact
