import KiwiLean.R412.RationalColour
import KiwiLean.R412.RationalSites
import KiwiLean.R412.ClockScales

/-!
# R412: the normalized direction metric is computed exactly

At each of the two thresholds, maximize the individual retained
profile jumps together with their normalized signed sum. No real
extremizer search or threshold approximation occurs.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset

namespace KiwiLean.R412.Bump.Exact
open Threshold Shifts.Exact

namespace Strip

variable {X I : Type*} {n : ℕ} {D : ℝ} (Q : Strip X n)
  (B : Weights I X) (s ε K : ℚ)

def beta (i : Fin (n+1)) (x : X) := B.colour Q.left (Q.value i) s ε K x

def coord (S : Finset (Fin (n+1))) : Option S → X → ℚ
  | none => fun x => (∑ i : S, (Q.beta B s ε K i x - Q.beta B s ε K i Q.left)) / Q.norm
  | some i => Q.beta B s ε K i.val

def peakFor (S : Finset (Fin (n+1))) (x y : X) :=
  univ.sup' univ_nonempty fun i => |Q.coord B s ε K S i x - Q.coord B s ε K S i y|

def peak (x y : X) := Q.peakFor B s ε K (Q.chosen ε) x y

def eta (s lam b K : ℚ) (x y : X) :=
  max (Q.peak B s (lam/(10*b)) K x y) (Q.peak B s (1000*lam) K x y)

variable {Q B} {C : Chain X n D} {A : Family I X} (H : Q.Models C) (hB : B.Models A)

include H hB

theorem Models.beta_eq (i : Fin (n+1)) (x : X) :
    (Q.beta B s ε K i x:ℝ) = A.dyed C.raw.left (C.raw.value i) s ε K x := by
  rw [beta,H.left]
  exact hB.colour_eq _ (H.value i) _ _ _ _

theorem Models.coord_eq (hs : 0 ≤ (s:ℝ)) (he : 0 < (ε:ℝ))
    (i : Option (C.selected ε)) (x : X) :
    (Q.coord B s ε K (C.selected ε) i x:ℝ) = (C.net A hs he K).coord i x := by
  cases i with
  | some i => exact H.beta_eq s ε K hB i x
  | none =>
    rw [coord,Rat.cast_div,Rat.cast_sum,H.norm,H.left]
    simp only [Rat.cast_sub,H.beta_eq s ε K hB]
    rfl

theorem Models.peak_eq (hs : 0 ≤ (s:ℝ)) (he : 0 < (ε:ℝ)) :
    ∀ x y, (Q.peak B s ε K x y:ℝ) = (C.net A hs he K).peak x y := by
  intro x y
  rw [peak,H.chosen_eq,peakFor,Net.peak]
  apply sup_cast
  intro i
  rw [Rat.cast_abs,Rat.cast_sub,H.coord_eq s ε K hB hs he,H.coord_eq s ε K hB hs he]

theorem Models.eta_eq (lam b : ℚ)
    (hs : 0 ≤ (s:ℝ)) (hl : 0 < (lam:ℝ)) (hb : 0 < (b:ℝ)) :
    Scores (Q.eta B s lam b K) (C.eta A hs hl hb K) := by
  intro x y
  have pair (ε : ℚ) (u : ℝ) (hu : (ε:ℝ) = u) (hp : 0 < u) :
      (Q.peak B s ε K x y:ℝ) = (C.net A hs hp K).peak x y := by
    subst u
    exact H.peak_eq s ε K hB hs hp x y
  have h₁ := pair (lam/(10*b)) ((lam:ℝ)/(10*b)) (by push_cast; rfl) (by positivity)
  have h₂ := pair (1000*lam) (1000*(lam:ℝ)) (by push_cast; rfl) (by positivity)
  rw [eta,Rat.cast_max,h₁,h₂]
  rfl

end Strip
end KiwiLean.R412.Bump.Exact
