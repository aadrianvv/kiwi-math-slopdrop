import KiwiLean.R412.PriceCheck
import KiwiLean.R412.RenderedOrders

/-!
# R412: the ribbon verifier accepts the actual greedy realization

The split certified here is the one supplied by the static
sockets. Thus an existential realization by an unrelated host
does not suffice for this proof.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 650000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing
open Stretch.Cone.Run Markers

namespace Frame

variable {X E F A : Type*}

theorem render_cap [Fintype X] [DecidableEq F] (o : List E) (piece : E → F)
    (src dst : F → X ⊕ A) (internal : E → Bool) (G : SimpleGraph X) (hg : G.Connected)
    (n : ℕ) (hn : n ≤ Fintype.card X) (order : E → List X)
    ⦃x y m⦄ (h : (render o piece src dst internal G.dist n order).net x y m) :
    m ≤ Fintype.card X := by
  obtain ⟨g,_,rfl⟩ := h
  simp only [render]
  split
  · cases x with
    | inr _ => exact hn
    | inl x =>
      cases y with
      | inr _ => exact hn
      | inl y =>
        obtain ⟨p,hp⟩ := (hg x y).exists_walk_length_eq_dist
        change G.dist x y ≤ _
        exact hp ▸ (p.isPath_of_length_eq_dist hp).length_lt.le
  exact hn

end Frame

namespace Scheme.Catalogue.Junctions
open Adaptive Bump Perturbation Perturbation.Exact

variable {X J I : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
  {C : R.Catalogue} {N : C.Junctions}
  {P : ∀ e, N.Road e} {Z : E → Course X}
  {V V₀ E₀ : Type*} {Y F : Type} {H₀ : Diagram V₀ E₀} [Fintype V] {G : SimpleGraph V}
  [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
  {T : R.Trial} {H : R.LocalTests} {W : Series T.D (levels (Fintype.card X)) R.M}
  {σ : Grid X E R.b} {D : C.Choice T H W σ}
  [Fintype Y] [Fintype F] [Fintype E₀]

theorem Linkage.verify (B₀ : Linkage P H₀ Y F) (A : Augmentation G R.graph)
    (sk : Skeleton D P Z) {o : List E} (ho : ∀ e, e ∈ o)
    {orders : E → List X} (hh : ∀ e, (Z e).order = orders e)
    {g : Adj V} (hg : Represents g G) {K : ℝ} (hk : 0 ≤ K)
    (hc : Certified H₀ G (Sum.inl ∘ A.inc) K (B₀.sockets.frame (Fintype.card V) o orders)) :
    ∃ q, (B₀.sockets.frame (Fintype.card V) o orders).verify
        (B₀.split.diagram.turn B₀.flip) B₀.sockets.vertex g
        (Sum.inl ∘ A.inc) (Fintype.card X) = some q ∧ (q:ℝ) ≤ K := by
  obtain ⟨M⟩ := sk.interiors
  have hd := (B₀.sockets.frame_spec ho (Fintype.card V) hh M).1
  have hn := Fintype.card_le_of_injective A.inc A.left.injective
  exact Frame.verify_complete _ _ _ _ _ hg hk ⟨B₀.sockets.divide M,rfl,hd.symm⟩
    (Frame.render_cap o B₀.sockets.piece _ _ _ R.graph H.connected _ hn orders) hc

#print axioms Linkage.verify
end Scheme.Catalogue.Junctions
end KiwiLean.R412.Routing
