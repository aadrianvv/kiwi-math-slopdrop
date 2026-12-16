import KiwiLean.R412.RationalRanges

/-!
# R412: the localized common-deletion bump with rational data

All maxima/minima, interval endpoints, deletion tests, and the final
taper are computed over rationals. A table relation to the geometric
patch suffices; no real-valued operation occurs in evaluation.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Bump.Exact
open Threshold Shifts.Exact

structure Table (X : Type*) where
  carrier : Finset X
  region : Finset X
  blocked : Finset X
  color : X → X
  metric : X → X → ℚ
  previous : X → X → ℚ
  profile : X → X → ℚ

namespace Table
variable {X I : Type*}

structure Models (Q : Table X) (P : Patch X X) : Prop where
  carrier : Q.carrier = P.carrier
  region : Q.region = P.region
  blocked : Q.blocked = P.blocked
  color : Q.color = P.color
  metric : Scores Q.metric P.metric
  previous : Scores Q.previous P.previous
  profile : Scores Q.profile P.profile

variable [DecidableEq X] (Q : Table X) (R : Weights I X)

def inside := Q.carrier ∩ Q.region

def fence (j : X) := Q.inside.filter fun x => Q.color x ≠ j ∨ x ∈ Q.blocked

def raw (θ : ℚ) (j x : X) := wallQ Q.metric (Q.fence j) θ x

def own (θ : ℚ) (x : X) := Q.raw θ (Q.color x) x

def sample (i : I) := R.points i ∩ Q.inside

def lower (z : X) (F : Finset X) (θ : ℚ) :=
  if ∀ x ∈ F, ∀ y ∈ F, Q.color x = Q.color y then lowQ z F (Q.own θ) else 0

def marks (z : X) (θ : ℚ) : Marking I ℚ where
  labels := R.labels
  mass := R.mass
  lo i := Q.lower z (Q.sample R i) θ
  hi i := highQ z (Q.sample R i) (Q.own θ)

variable {Q R} {P : Patch X X} {A : Family I X}

lemma Models.inside_eq (H : Q.Models P) : Q.inside = P.inside := by
  ext
  simp [inside,Patch.inside,H.carrier,H.region]

lemma Models.raw_eq (H : Q.Models P) (θ : ℚ) (j x : X) :
    (Q.raw θ j x:ℝ) = P.raw θ j x := by
  have he : Q.fence j = P.fence j := by
    ext
    simp [fence,Patch.fence,H.inside_eq,H.color,H.blocked]
  rw [raw,he,wall_cast H.metric]
  rfl

lemma Models.own_eq (H : Q.Models P) (θ : ℚ) (x : X) :
    (Q.own θ x:ℝ) = P.own θ x := by
  rw [own,H.raw_eq,H.color]
  rfl

lemma Models.lower_eq (H : Q.Models P) (θ : ℚ) (z : X) (F : Finset X) :
    (Q.lower z F θ:ℝ) = P.lower z F θ := by
  rw [lower,H.color,Patch.lower]
  by_cases hu : P.uniform F
  · rw [ite_eq_left hu]
    unfold Patch.uniform at hu
    rw [ite_eq_left hu,low_cast (H.own_eq θ)]
  rw [ite_eq_right hu]
  unfold Patch.uniform at hu
  rw [ite_eq_right hu,Rat.cast_zero]

lemma Models.marks_eq (H : Q.Models P) (hR : R.Models A) (z : X) (θ : ℚ) :
    (Q.marks R z θ).asReal = P.marks A z θ := by
  have hs (i : I) : Q.sample R i = P.sample A i := by
    ext
    simp [sample,Patch.sample,hR.points,H.inside_eq]
  unfold Marking.asReal marks Patch.marks
  simp only [hR.labels,hR.mass,hs,H.lower_eq,high_cast (H.own_eq θ),Patch.upper]

variable [Fintype X]

def value (Q : Table X) (R : Weights I X) (z : X) (θ B s : ℚ) (j x : X) :=
  let t := min (wallQ Q.previous Q.carrierᶜ (s*θ) x) (wallQ Q.profile Q.regionᶜ (s*θ) x)
  min ((Q.marks R z θ).profile 0 θ B s (Q.raw θ j x)) t

theorem Models.value_eq (H : Q.Models P) (hR : R.Models A) (z : X)
    (θ B s : ℚ) (j x : X) : (Q.value R z θ B s j x:ℝ) = P.value A z θ B s j x := by
  have hc : Q.carrierᶜ = (letI : DecidableEq X := fun a b => Classical.propDecidable (a = b)
      P.carrierᶜ) := by ext; simp [H.carrier]
  have hr : Q.regionᶜ = (letI : DecidableEq X := fun a b => Classical.propDecidable (a = b)
      P.regionᶜ) := by ext; simp [H.region]
  simp only [value,Rat.cast_min,Marking.profile_cast,H.marks_eq hR,H.raw_eq,Rat.cast_zero,
    wall_cast H.previous,wall_cast H.profile,Rat.cast_mul,hc,hr]
  rfl

#print axioms Models.value_eq
end Table
end KiwiLean.R412.Bump.Exact
