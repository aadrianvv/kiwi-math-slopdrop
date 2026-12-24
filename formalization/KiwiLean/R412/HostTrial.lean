import KiwiLean.R412.HostLayout

/-!
# R412: the accepted trial yields a fixed-host subdivision

Every passing draw supplies the actual positive-length subdivision.
The weaker existence corollary starts at the concrete matrix/search
certificate. Neither statement assumes a purported layout, a
chosen score, an order, a separation or a distance estimate.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Markers

def Diagram.Distortion {V V₀ E₀ : Type*} (H₀ : Diagram V₀ E₀)
    (G : SimpleGraph V) (k : ℝ) :=
  ∃ (Y : Type) (_ : Fintype Y) (F : Net Y) (f : V → Y),
    H₀.Realizes F ∧ Positive F ∧ Function.Injective f ∧
    ∀ x y, gd G x y ≤ distance F (f x) (f y) ∧ (distance F (f x) (f y) : ℝ) ≤ k*gd G x y

namespace Scheme.Catalogue.Junctions
open Adaptive Bump Perturbation PrivateGrid

variable {X B L E : Type} {J I : Type*} [Fintype L] {R : Scheme X J I B L E}
  {C : R.Catalogue} {N : C.Junctions} (S : N.Ports)
  [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
  (P : R.Tracks) (H : R.LocalTests)
  {V V₀ E₀ : Type*} {Y F : Type} {H₀ : Diagram V₀ E₀} [Fintype V] {G : SimpleGraph V}
  [Fintype B] [Nonempty E] [Fintype Y]

theorem Ports.host_trial (T : R.Trial)
    (htree : TreeList R.graph R.trees R.W) (U : R.Pins) (K : R.Collars)
    (hδ : Coarse.delta R.b ≤ R.Δ) {axis : C.Axes} (g : Stops axis (S.roads P H))
    (A : Augmentation G R.graph) (hs : G.Connected)
    (ha : ∀ x y, G.Adj x y → R.graph.Adj (A.inc x) (A.inc y))
    (hc : ∀ x, ∃ j, gd R.graph (R.anchor j) x ≤ R.Δ*R.D)
    (B₀ : Linkage (S.roads P H) H₀ Y F)
    {h p : ℕ} (hV : 2 ≤ Fintype.card V) (hu : Fintype.card X ≤ Fintype.card V + h)
    (hb : R.b ≤ h) (hd : R.Δ ≤ h) (he : Fintype.card E ≤ h) (ht : Fintype.card B ≤ h)
    (hx : R.auxiliary.card ≤ h) (hW : R.W ≤ h * levels (Fintype.card X)^p) :
    ∃ W : Series T.D (levels (Fintype.card X)) R.M,
      let rejected := T.crowded W (C.jobs T H) C.radius
      2 * PrivateGrid.mass rejected ≤ Fintype.card (Grid X E R.b) ∧
      (∃ t : ℝ, HasSum (rejectPrefix rejected) t ∧ t ≤ 2) ∧
      (∃ σ, ¬rejected σ) ∧
      ∀ σ, ¬rejected σ → ∃ (D : C.Choice T H W σ) (Z : E → Course X),
        Skeleton D (S.roads P H) Z ∧
        InstalledOn (R := R) H₀ F A Z
          (Polylog.factor h p * R.D * Real.log (2*(Fintype.card V:ℝ))^(p+28)) := by
  obtain ⟨W,h₁,h₂,h₃,h₄⟩ := S.trial_layout P H T htree U K hδ g A hs ha hc
    (f := id) (back := id) (fun _ => rfl) (fun _ _ => False) hV hu hb hd he ht hx hW
  refine ⟨W,h₁,h₂,h₃,fun σ hσ => ?_⟩
  obtain ⟨D,Z,sk,_,_,hp⟩ := h₄ σ hσ
  rw [reinsert_identity] at hp
  exact ⟨D,Z,sk,B₀.install A hs sk hp⟩

theorem Ports.from_solved [Fintype F] (sol : R.Solved)
    (htree : TreeList R.graph R.trees R.W) (U : R.Pins) (K : R.Collars)
    (hδ : Coarse.delta R.b ≤ R.Δ) {axis : C.Axes} (g : Stops axis (S.roads P H))
    (A : Augmentation G R.graph) (hs : G.Connected)
    (ha : ∀ x y, G.Adj x y → R.graph.Adj (A.inc x) (A.inc y))
    (hc : ∀ x, ∃ j, gd R.graph (R.anchor j) x ≤ R.Δ*R.D)
    (B₀ : Linkage (S.roads P H) H₀ Y F)
    {h p : ℕ} (hV : 2 ≤ Fintype.card V) (hu : Fintype.card X ≤ Fintype.card V + h)
    (hb : R.b ≤ h) (hd : R.Δ ≤ h) (he : Fintype.card E ≤ h) (ht : Fintype.card B ≤ h)
    (hx : R.auxiliary.card ≤ h) (hW : R.W ≤ h * levels (Fintype.card X)^p) :
    H₀.Distortion G (Polylog.factor h p * R.D * Real.log (2*(Fintype.card V:ℝ))^(p+28)) := by
  obtain ⟨x⟩ := H.connected.nonempty
  obtain ⟨T⟩ := sol.trial H.toChecks x
  obtain ⟨_,_,_,⟨σ,hσ⟩,hp⟩ :=
    S.host_trial P H T htree U K hδ g A hs ha hc B₀ hV hu hb hd he ht hx hW
  obtain ⟨_,Z,_,J,hJ⟩ := hp σ hσ
  exact ⟨X ⊕ F,inferInstance,reinsert (layout R.graph Z) Sum.inl J (Fintype.card V),
    Sum.inl ∘ A.inc,hJ⟩

end Scheme.Catalogue.Junctions
end KiwiLean.R412.Routing
