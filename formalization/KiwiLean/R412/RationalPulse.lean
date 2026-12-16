import KiwiLean.R412.RationalRadius
import KiwiLean.R412.AlignedScores

/-!
# R412: the unnormalized directional pulse at the returned LP point

Only columns of the LP point and the static tables enter the initial
score. The two chosen nets at each level are the ones used for the
directional metric. They can be used again without a geometric oracle.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000
open Finset
namespace KiwiLean.R412.Bump.Exact
open Threshold Adaptive

namespace Strip

variable {X I : Type*} {n : ℕ} {D : ℝ} {Q : Strip X n} {B : Weights I X}
    {C : Chain X n D} {A : Family I X}

def total (Q : Strip X n) (B : Weights I X) (s ε K : ℚ) (x : X) :=
  Q.coord B s ε K (Q.chosen ε) none x * Q.norm

theorem Models.total_eq (H : Q.Models C) (hB : B.Models A) (s ε K : ℚ)
    (hs : 0 ≤ (s:ℝ)) (he : 0 < (ε:ℝ)) (x : X) :
    (Q.total B s ε K x:ℝ) = (C.net A hs he K).total x := by
  rw [total,H.chosen_eq,Rat.cast_mul,H.coord_eq s ε K hB hs he,H.norm,Net.total_eq]
  rfl

end Strip

namespace Tables

variable {X I B L E : Type*} {N m M : ℕ} {n : E → ℕ}
    (T : Tables X I L E N m n) [DecidableEq X]

def spacing (M : ℕ) (u : Bool) :=
  if u then 1000*T.lambda M else T.lambda M / (10*T.b)

def part (M : ℕ) (y : Point m) (e : E) (j : Fin (N+1)) (u : Bool) (x : X) :=
  (T.strip y j e).total (T.labels.onEdge (T.support e)) (T.scale j) (T.spacing M u) T.K x

def pulse (M : ℕ) (y : Point m) (e : E) (x : X) :=
  ∑ j, (T.part M y e j false x + T.part M y e j true x)

def score (M : ℕ) (D t : ℚ) (raw : E → X → ℚ) (y : Point m) (e : E) (x : X) :=
  t * T.radius D raw e x + T.pulse M y e x

namespace Matches

variable [Fintype L] [DecidableEq L] [Fintype X] {aux : X → Prop} {b : ℝ}
    {S : Sheet X I B L E N} {J : S.Columns ↪ Fin m} {y : Point m} {C : Clock X I M N m}
    {T : Tables X I L E N m S.steps} (H : T.Matches J aux b) (O : S.Aligned J aux b y C)

include H

omit [DecidableEq X] in
lemma spacing_eq (M : ℕ) (u : Bool) :
    (T.spacing M u:ℝ) = Sheet.Aligned.spacing M b u := by
  cases u <;> simp [spacing,Sheet.Aligned.spacing,H.lambda_eq,H.b_eq]

theorem part_eq (e : E) (j : Fin (N+1)) (u : Bool) (x : X) :
    (T.part M y e j u x:ℝ) = (O.net e j u).total x := by
  have pair (ε : ℚ) (t : ℝ) (hh : (ε:ℝ) = t) (he : 0 < t) :
      ((T.strip y j e).total (T.labels.onEdge (S.support e)) (S.scale j) ε S.K x:ℝ) =
        ((O.chain j e).net (S.labels.onSupport (S.support e)) (O.hs j).le he S.K).total x := by
    subst t
    exact (H.strip_eq O j e).total_eq (H.labels.onEdge (S.support e)) _ _ _ _ he x
  rw [part,H.support,H.scale,H.K]
  exact pair _ _ (H.spacing_eq M u) (O.step u)

theorem score_eq {D : ℚ} {raw : E → X → ℚ} (hD : (D:ℝ) = S.D)
    (ht : ∀ e x, (raw e x:ℝ) = (S.ruler e).ρ x) (t : ℚ) (e : E) (x : X) :
    (T.score M D t raw y e x:ℝ) = O.score e t x := by
  simp only [score,pulse,Rat.cast_add,Rat.cast_mul,Rat.cast_sum,H.radius_eq hD ht,H.part_eq O]
  rfl

#print axioms Strip.Models.total_eq
#print axioms score_eq
end Matches
end Tables
end KiwiLean.R412.Bump.Exact
