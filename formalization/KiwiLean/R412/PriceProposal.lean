import KiwiLean.R412.PriceComplete
import KiwiLean.R412.PriceSubmit
import KiwiLean.R412.GreedyHost
import KiwiLean.R412.GuardActual

/-!
# R412: actual verified procedure on the finite guessing tables

Every random failure, including failure on an incorrect geometric
guess, has a uniform expected-attempt bound. Every reported result
is verified. A true guess is never discarded and, on every tape
which does not request another draw, has the approximation guarantee
for the original source size.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 1800000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Markers

namespace Scheme.Catalogue.Junctions
open Adaptive Bump Perturbation Perturbation.Exact PrivateGrid

variable {X B L E : Type} {J I : Type*} [Fintype L] {R : Scheme X J I B L E}
  {C : R.Catalogue} {N : C.Junctions} (S : N.Ports)
  [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
  (P : R.Tracks) (H : R.LocalTests)
  {V V₀ E₀ : Type*} {Y F : Type} {H₀ : Diagram V₀ E₀} [Fintype V] {G : SimpleGraph V}
  [Fintype B] [Nonempty E] [Fintype Y]

variable {Z M : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Fintype M]
  {f : Interpolation R.graph Z} {T : Host Z E} {U₀ : B → Type*}
  {A₀ : E → ProjectionAxis X R.D}

variable [DecidableEq B] [DecidableEq E] [DecidableEq (R.sheet.Rows (m := R.sheet.size))]


variable [Fintype F] [Fintype E₀]
open Stretch.Cone.Run

variable {P₀ : ∀ e, N.Road e}

def Linkage.propose (B₀ : Linkage P₀ H₀ Y F)
    (raw : E → X → ℚ) (u : X → Bool) (x : X)
    (o : List E) (r : List C.Pick) (g₀ : Adj V) (a : V → X) (w : R.RoundTape) :=
  (B₀.sockets.blueprint (Fintype.card V) o r).submit (C.menu raw u) R.tables
    (R.sheet.matrix R.sheet.indices) univ.toList (Tests.blockBits R.enc) x
    (univ.filter fun y => u y = true) (B₀.split.diagram.turn B₀.flip) B₀.sockets.vertex
    g₀ (Sum.inl ∘ a) (Program.pos R x) w

variable (B₀ : Linkage P₀ H₀ Y F) (raw : E → X → ℚ) (u : X → Bool) (x : X)
  (o : List E) (r : List C.Pick) (g₀ : Adj V) (a : V → X)

theorem Linkage.propose_retry :
    let bad := fun w => B₀.propose raw u x o r g₀ a w = none
    prob bad ≤ 7/8 ∧ ∃ c : ℝ, HasSum (rejectPrefix bad) c ∧ c ≤ 8 := by
  intro bad
  have he : bad = fun w => C.guard raw u x w = none :=
    funext fun _ => propext Option.map_eq_none_iff
  rw [he]
  exact C.retry raw u x

omit [Nonempty E] in
theorem Linkage.propose_sound (hg : Represents g₀ G) (hc : G.Connected)
    (w : R.RoundTape) {Q : Frame (X ⊕ F) B₀.split.Gap} {q : ℚ}
    (h : B₀.propose raw u x o r g₀ a w = some (some (Q,q))) :
    0 ≤ q ∧ Q.Fees (Fintype.card X) ∧ Certified H₀ G (Sum.inl ∘ a) q Q := by
  exact Blueprint.submit_sound (C.menu raw u) R.tables (R.sheet.matrix R.sheet.indices)
    univ.toList (Tests.blockBits R.enc) x (univ.filter fun y => u y = true)
    B₀.sockets.vertex g₀ (Sum.inl ∘ a) (S := B₀.split) (r := B₀.flip)
    (B₀.sockets.blueprint (Fintype.card V) o r) hg hc (Program.pos R x) w h

#print axioms Linkage.propose_retry
#print axioms Linkage.propose_sound
end Scheme.Catalogue.Junctions
end KiwiLean.R412.Routing
