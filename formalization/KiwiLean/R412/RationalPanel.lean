import KiwiLean.R412.RationalGrid
import KiwiLean.R412.RationalSharing
import KiwiLean.R412.RationalBuckets
import KiwiLean.R412.RationalPulse

/-!
# R412: the arithmetic panel, its nominal extensions and every tie

Only cuts, endpoints, leaves, orientation bits, tag bits and the
named pair and edge are static. Costs, shifts, radii, maximizing
pairs and bins are computed from the actual point and tape.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Perturbation.Exact
open Bump.Exact Adaptive

structure Signals (X E : Type*) where
  score : E → X → ℚ
  length : E → ℚ
  forbidden : E → Finset X
  amp : ℚ
  longer : ℚ

structure Name (X E : Type*) where
  V : Type
  F : Type
  K : Type
  [edges : Fintype F]
  [leaves : Fintype K]
  side : F → V → Bool
  u : F → V
  v : F → V
  base : F → E
  reverse : F → Bool
  back : F → Bool
  front : F → Bool
  root : V
  leaf : K → V
  tag : X → Bool
  g : F
  a : K
  b : K

attribute [instance] Name.edges Name.leaves

variable {X I E L A : Type*} {N m M l k : ℕ} {n : E → ℕ}

def signals [Fintype E] [DecidableEq X] (T : Tables X I L E N m n)
    (M l : ℕ) (D t : ℚ) (raw : E → X → ℚ) (Y : E → Finset X) (y : Point m)
    [Fintype X] : Signals X E :=
  let f := T.score M D t raw y
  let length := fun e => f e (T.right e)
  let peak := if h : (univ : Finset E).Nonempty then univ.sup' h length else 0
  let lip := ((l+4:ℕ):ℚ)*M
  let amp := 1000*T.b^2*lip
  ⟨f,length,Y,amp,100*T.b*(1+(amp*peak + lip*Fintype.card X))⟩

namespace Name

variable (A : Name X E) (S : Signals X E)

def scaled (e : A.F) := S.amp*S.length (A.base e)
def margin (e : A.F) := S.longer - A.scaled S e
def left (e : A.F) := if A.back e then A.margin S e else 0
def right (e : A.F) := if A.front e then A.margin S e else 0
def shift (e : A.F) := A.left S e + if A.reverse e then A.scaled S e else 0
def sign (e : A.F) : ℚ := if A.reverse e then -1 else 1

def cuts : Cuts A.V A.F where
  side := A.side
  u := A.u
  v := A.v
  cost e := A.left S e + A.scaled S e + A.right S e

def channels : Channels X E A.F where
  base := A.base
  forbidden e := S.forbidden (A.base e)
  initial x e := A.shift S e + A.sign e * (S.amp*S.score (A.base e) x)
  sign := A.sign

variable [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]

def classify (d : X → X → ℚ) (c : Paint X l M) (σ : Slots X E l M → Fin k) (x : X) :=
  let z := (A.channels S).scores d c x σ
  let Q := A.cuts S
  if A.tag x && Q.owns A.root A.leaf A.g A.a A.b z then
    some (Q.point A.root A.leaf A.a A.b z (A.u A.g)) else none

def sharing (d : X → X → ℚ) (c : Paint X l M) (r : ℚ) :=
  (A.cuts S).sharing A.root A.leaf A.g A.a A.b ((A.channels S).scores d c (m := k)) A.tag r

end Name

variable [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [Fintype A]

def check (names : A → Name X E) (width : A → ℚ) (B : Weights I X) (z : I → X)
    (S : Signals X E) (d : X → X → ℚ) (c : Paint X l M) (limit : ℚ)
    (σ : Slots X E l M → Fin k) :=
  Perturbation.Exact.over (fun i => weight B z d (width i)) (fun i => (names i).sharing S d c (width i)) limit σ

theorem classify_iff (A : Name X E) (S : Signals X E) (d : X → X → ℚ)
    (c : Paint X l M) (σ : Slots X E l M → Fin k) (x : X) (t : ℚ) :
    A.classify S d c σ x = some t ↔
      let z := (A.channels S).scores d c x σ
      let Q := A.cuts S
      A.tag x = true ∧ Q.owns A.root A.leaf A.g A.a A.b z = true ∧
        Q.point A.root A.leaf A.a A.b z (Q.u A.g) = t := by
  simp [Name.classify,Name.cuts,and_assoc]

#print axioms classify_iff
end KiwiLean.R412.Perturbation.Exact
