import KiwiLean.R412.RationalPatch
import KiwiLean.R412.ClockStage

/-!
# R412: the exact rational metric for an entire clock level

Only finite products over cells, maxima, and table lookups are needed
after the evaluation of each rational bump. The proof compares every
component, including the two distinguished preceding distances.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Bump.Exact
open Threshold Shifts.Exact

structure Layer (X T : Type*) where
  carriers : T → Finset X
  blocked : Finset X
  previous : X → X → ℚ
  profile : X → X → ℚ
  path : T → X → X → ℚ

namespace Layer
variable {X T I : Type*} {M : ℕ}

structure Models (Q : Layer X T) (L : Level X T) : Prop where
  carriers : Q.carriers = L.carriers
  blocked : Q.blocked = L.blocked
  previous : Scores Q.previous L.previous
  profile : Scores Q.profile L.profile
  path : ∀ t, Scores (Q.path t) (L.path t)

variable [Fintype X] [DecidableEq X] (Q : Layer X T) (c : Colors X T M)

def patch (t : T) (q : Fin M) (r : X) (p : Fin M) : Table X where
  carrier := Q.carriers t
  region := univ.filter fun x => c.outer q x = r
  blocked := Q.blocked
  color := c.inner t p
  metric := Q.path t
  previous := Q.previous
  profile := Q.profile

lemma Models.patch_eq {Q : Layer X T} {L : Level X T} (H : Q.Models L)
    (t : T) (q : Fin M) (r : X) (p : Fin M) :
    (Q.patch c t q r p).Models (L.patch c t q r p) := by
  refine ⟨congrFun H.carriers t,?_,H.blocked,rfl,H.path t,H.previous,H.profile⟩
  ext
  simp [patch,Level.patch]

variable (R : Weights I X) (z : X) (θ B s : ℚ)

def bump (i : Slot X T M) : X → ℚ :=
  (Q.patch c i.1 i.2.1 i.2.2.1 i.2.2.2.1).value R z θ B s i.2.2.2.2

def part : Option (Option (Slot X T M)) → X → X → ℚ
  | none => Q.previous
  | some none => Q.profile
  | some (some i) => fun x y => |Q.bump c R z θ B s i x - Q.bump c R z θ B s i y|

lemma Models.part_eq {Q : Layer X T} {L : Level X T} {R : Weights I X} {A : Family I X}
    (H : Q.Models L) (hR : R.Models A) (x y : X) (k : Option (Option (Slot X T M))) :
    (Q.part c R z θ B s k x y:ℝ) =
      component L.previous L.profile (L.bump c A z θ B s) k x y := by
  rcases k with _|(_|i)
  · exact H.previous x y
  · exact H.profile x y
  simp only [part,component,bump,Level.bump,Rat.cast_abs,Rat.cast_sub,
    Table.Models.value_eq (Models.patch_eq c H _ _ _ _) hR]

variable [Fintype T]

def dist (x y : X) :=
  univ.sup' univ_nonempty fun k => Q.part c R z θ B s k x y

theorem Models.metric_eq {Q : Layer X T} {L : Level X T} {R : Weights I X} {A : Family I X}
    (H : Q.Models L) (hR : R.Models A) :
    Scores (Q.dist c R z θ B s) (L.metric c A z θ B s) :=
  fun x y => sup_cast univ_nonempty (Models.part_eq c z θ B s H hR x y)

#print axioms Models.metric_eq
end Layer
end KiwiLean.R412.Bump.Exact
