import KiwiLean.R412.RationalAlignment
import KiwiLean.R412.AlignedRadial
import KiwiLean.R412.CoarseProjection

/-!
# R412: the last vector from the rational site and LP tables

The radial entries use the *untrimmed* projections. For a graph axis
all these projections are half-integers obtained by three integer
distance lookups. The opposite endpoint is the last stored site.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace KiwiLean.R412.Bump.Exact.Tables
open Adaptive Shifts.Exact

variable {X I B L E : Type*} {N m M : ℕ} {n : E → ℕ}
    (T : Tables X I L E N m n)

def right (e : E) := T.site e (Fin.last (n e))

def project (d : E → X → X → ℕ) (e : E) (x : X) : ℚ :=
  ((d e (T.left e) x:ℚ) + d e (T.left e) (T.right e) - d e (T.right e) x)/2

def radius (D : ℚ) (raw : E → X → ℚ) (e : E) (x : X) :=
  min (max 0 (raw e x/D-10)) (max 0 (raw e (T.right e)/D-20))

def vector [DecidableEq X] (M : ℕ) (D : ℚ) (raw : E → X → ℚ) (y : Point m) :
    Option (Fin (N+1)) → E → X → X → ℚ
  | none => fun e x z => |T.radius D raw e x - T.radius D raw e z|
  | some j => T.normalized M y j

namespace Matches

variable [Fintype L] [DecidableEq L] [Fintype X] {aux : X → Prop} {b : ℝ}
    {S : Sheet X I B L E N} {J : S.Columns ↪ Fin m} {y : Point m} {C : Clock X I M N m}
    {T : Tables X I L E N m S.steps} (H : T.Matches J aux b)

include H

lemma right_eq (e : E) : T.right e = (S.ruler e).right := by
  rw [right,H.site]
  exact (S.ruler e).last

theorem project_eq {d : E → X → X → ℕ} {P : E → PseudoMetricSpace X}
    (hd : ∀ e x z, (d e x z:ℝ) = pdist (P e) x z)
    (e : E) (x : X) :
    (T.project d e x:ℝ) = Coarse.rho (P e) (S.ruler e).left (S.ruler e).right x := by
  simp only [project,Coarse.rho,H.right_eq,H.left]
  push_cast
  rw [hd,hd,hd]

variable {D : ℚ} {raw : E → X → ℚ} (hD : (D:ℝ) = S.D)
    (ht : ∀ e x, (raw e x:ℝ) = (S.ruler e).ρ x)

include hD ht

lemma radius_eq (e : E) (x : X) : (T.radius D raw e x:ℝ) = S.radial e x := by
  simp only [radius,H.right_eq,Sheet.radial,Coarse.radial,Rat.cast_min,Rat.cast_max]
  push_cast
  rw [hD,ht,ht]

theorem vector_eq [DecidableEq X] (O : S.Aligned J aux b y C) (i : Option (Fin (N+1))) (e : E) :
    Scores (T.vector M D raw y i e) (O.vector i e) := by
  cases i with
  | some j => exact H.normalized_eq O j e
  | none =>
    intro x z
    change ((|T.radius D raw e x - T.radius D raw e z|:ℚ):ℝ) =
      |S.radial e x - S.radial e z|
    rw [Rat.cast_abs,Rat.cast_sub,H.radius_eq hD ht,H.radius_eq hD ht]

#print axioms project_eq
#print axioms vector_eq
end Matches
end KiwiLean.R412.Bump.Exact.Tables
