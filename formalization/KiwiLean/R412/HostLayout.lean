import KiwiLean.R412.SocketPricing
import KiwiLean.R412.LateReinsert

/-!
# R412: the output is a genuine subdivision of the fixed host

A linkage assigns each course to a different gap of a first
subdivision, matching the ports and the open terminal tips.
Installing the ordered interior lists gives a second subdivision.
No independent assumption on the final topology or on distances
through the unused arcs is required.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Markers

namespace Scheme.Catalogue.Junctions
open Adaptive Bump Perturbation PrivateGrid

variable {X J I : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
  {C : R.Catalogue} {N : C.Junctions}
  {P : ∀ e, N.Road e} {Z : E → Course X}
  {V V₀ E₀ : Type*} {Y F : Type} {H₀ : Diagram V₀ E₀} [Fintype V] {G : SimpleGraph V}

structure Linkage (P : ∀ e, N.Road e) (H₀ : Diagram V₀ E₀) (Y F : Type) where
  split : H₀.Split Y
  flip : split.Gap → Bool
  sockets : Sockets P (split.diagram.turn flip) F

def InstalledOn (H₀ : Diagram V₀ E₀) (F : Type)
    (A : Augmentation G R.graph) (Z : E → Course X) (k : ℝ) :=
  ∃ J : X ⊕ F → X ⊕ F → Prop,
    let T := reinsert (layout R.graph Z) Sum.inl J (Fintype.card V)
    let f := (Sum.inl : X → X ⊕ F) ∘ A.inc
    H₀.Realizes T ∧ Positive T ∧ Function.Injective f ∧
    ∀ x y, gd G x y ≤ distance T (f x) (f y) ∧ (distance T (f x) (f y) : ℝ) ≤ k*gd G x y

variable [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
  {T : R.Trial} {H : R.LocalTests} {W : Series T.D (levels (Fintype.card X)) R.M}
  {σ : Grid X E R.b} {D : C.Choice T H W σ}
  [Fintype Y]

theorem Linkage.install (B₀ : Linkage P H₀ Y F)
    (A : Augmentation G R.graph) (hs : G.Connected) (sk : Skeleton D P Z)
    {k : ℝ} (hd : ∀ x y, gd G x y ≤ distance (layout R.graph Z) (A.inc x) (A.inc y) ∧
      (distance (layout R.graph Z) (A.inc x) (A.inc y) : ℝ) ≤ k * gd G x y) :
    InstalledOn (R := R) H₀ F A Z k := by
  obtain ⟨M⟩ := sk.interiors
  obtain ⟨ℓ,hℓ,he⟩ := B₀.sockets.lengths M _ (Fintype.card_pos_iff.mpr hs.nonempty)
    H.connected sk.distinct
  exact ⟨B₀.sockets.extra M,⟨Y,‹_›,B₀.split,B₀.flip,B₀.sockets.divide M,ℓ,hℓ,he⟩,
    late_reinsertion A hs H.connected sk.distinct hd _⟩

end Scheme.Catalogue.Junctions
end KiwiLean.R412.Routing
