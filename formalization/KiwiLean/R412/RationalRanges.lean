import KiwiLean.R412.RationalTrim
import KiwiLean.R412.RationalWinner
import KiwiLean.R412.TaperedBumps

/-! # R412: the exact rational wall and the observed endpoint functions -/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Bump.Exact
open Threshold Shifts.Exact

variable {X I : Type*}

lemma inf_cast {A : Finset X} (h : A.Nonempty)
    {f : X → ℚ} {g : X → ℝ} (he : ∀ x, (f x:ℝ) = g x) :
    ((A.inf' h f:ℚ):ℝ) = A.inf' h g := by
  apply le_antisymm
  · apply le_inf'
    intro x hx
    rw [← he]
    exact_mod_cast inf'_le f hx
  obtain ⟨x,hx,hx'⟩ := A.exists_mem_eq_inf' h f
  rw [hx',he]
  exact inf'_le g hx

lemma sup_cast {A : Finset X} (h : A.Nonempty)
    {f : X → ℚ} {g : X → ℝ} (he : ∀ x, (f x:ℝ) = g x) :
    ((A.sup' h f:ℚ):ℝ) = A.sup' h g := by
  apply le_antisymm
  · obtain ⟨x,hx,hx'⟩ := A.exists_mem_eq_sup' h f
    rw [hx',he]
    exact le_sup' g hx
  apply sup'_le
  intro x hx
  rw [← he]
  exact_mod_cast le_sup' f hx

def lowQ (z : X) (F : Finset X) (f : X → ℚ) :=
  if h : F.Nonempty then F.inf' h f else f z

def highQ (z : X) (F : Finset X) (f : X → ℚ) :=
  if h : F.Nonempty then F.sup' h f else f z

def wallQ (d : X → X → ℚ) (F : Finset X) (H : ℚ) (x : X) :=
  if h : F.Nonempty then min H (F.inf' h (d x)) else H

lemma low_cast {f : X → ℚ} {g : X → ℝ} (he : ∀ x, (f x:ℝ) = g x) (z : X) (F : Finset X) :
    (lowQ z F f:ℝ) = low z F g := by
  by_cases h : F.Nonempty
  · rw [lowQ,dite_eq_left h,low,dite_eq_left h,inf_cast h he]
  rw [lowQ,dite_eq_right h,low,dite_eq_right h,he]

lemma high_cast {f : X → ℚ} {g : X → ℝ} (he : ∀ x, (f x:ℝ) = g x) (z : X) (F : Finset X) :
    (highQ z F f:ℝ) = high z F g := by
  by_cases h : F.Nonempty
  · rw [highQ,dite_eq_left h,high,dite_eq_left h,sup_cast h he]
  rw [highQ,dite_eq_right h,high,dite_eq_right h,he]

lemma wall_cast {d : X → X → ℚ} {D : PseudoMetricSpace X} (hD : Scores d D)
    (F : Finset X) (H : ℚ) (x : X) :
    (wallQ d F H x : ℝ) = wall D F H x := by
  by_cases h : F.Nonempty
  · rw [wallQ,dite_eq_left h,wall,dite_eq_left h,Rat.cast_min,inf_cast h (hD x)]
  rw [wallQ,dite_eq_right h,wall,dite_eq_right h]

structure Weights (I X : Type*) where
  labels : Finset I
  mass : I → ℚ
  points : I → Finset X

structure Weights.Models (B : Weights I X) (A : Family I X) : Prop where
  labels : B.labels = A.labels
  mass : ∀ i, (B.mass i:ℝ) = A.mass i
  points : B.points = A.points

#print axioms wall_cast
end KiwiLean.R412.Bump.Exact
