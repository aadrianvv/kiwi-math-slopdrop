import KiwiLean.R412.RationalDirection
import KiwiLean.R412.RationalRoutes
import KiwiLean.R412.RationalClock
import KiwiLean.R412.AlignedProfiles

/-!
# R412: the executable profile and mask evaluator

One static table is shared by all objective refinements and all
restarts. The only fresh parameter is the rational LP point. Neither
the real distance table nor the minimizing chart is a runtime input.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset

namespace KiwiLean.R412.Bump.Exact
open Threshold Shifts.Exact
open Adaptive

structure Tables (X I L E : Type*) (N m : ℕ) (n : E → ℕ) where
  coor : Coordinates X m
  vertices : List X
  labels : Weights I X
  K : ℚ
  b : ℚ
  scale : ℕ → ℚ
  support : E → Finset X
  board : Board X L E
  left : E → X
  site : ∀ e, Fin (n e+1) → X
  norm : E → ℚ
  columns : Fin (N+1) → ∀ e, RulerIndex X I (n e) → Fin m

namespace Tables

variable {X I L E : Type*} {N m : ℕ} {n : E → ℕ} (T : Tables X I L E N m n)

def lambda (M : ℕ) : ℚ := (1/(100*M))/(100000*T.b)

def strip (y : Point m) (j : Fin (N+1)) (e : E) : Strip X (n e) where
  left := T.left e
  site := T.site e
  norm := T.norm e
  d x z := y (T.columns j e (.inl (x,z)))
  value i x := y (T.columns j e (.inr (i,.inl x)))

variable [DecidableEq X]

def normalized (M : ℕ) (y : Point m) (j : Fin (N+1)) (e : E) :=
  (T.strip y j e).eta (T.labels.onEdge (T.support e)) (T.scale j) (T.lambda M) T.b T.K

def profile (M : ℕ) (y : Point m) (j : ℕ) :=
  if h : j ≤ N then T.board.profile (T.normalized M y ⟨j,Nat.lt_succ_of_le h⟩) T.b
  else fun _ _ => (0:ℚ)

def blocked [Fintype X] (M : ℕ) (y : Point m) (j : ℕ) :=
  if h : j ≤ N then
    T.board.mask (fun e => (T.strip y ⟨j,Nat.lt_succ_of_le h⟩ e).d) (T.lambda M)
  else ∅

def kit [Fintype X] (M : ℕ) (y : Point m) : Kit X I M N m where
  values := y
  coor := T.coor
  vertices := T.vertices
  labels := T.labels
  K := T.K
  b := T.b
  s := T.scale
  profile := T.profile M y
  blocked := T.blocked M y

end Tables
end KiwiLean.R412.Bump.Exact
