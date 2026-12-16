import KiwiLean.R412.HostTrial

/-!
# R412: the second draw after an arbitrary valid partition choice

The padded partition series may be produced by any procedure once
the terminal clock and tower are fixed. Every series gives the same
success bound, and every passing perturbation yields a genuinely
subdivided host with positive integral lengths.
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

variable {X B L E : Type} {J I : Type*} [Fintype L] {R : Scheme X J I B L E}
  {C : R.Catalogue} {N : C.Junctions} (S : N.Ports)
  [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
  (P : R.Tracks) (H : R.LocalTests)
  {V V₀ E₀ : Type*} {Y F : Type} {H₀ : Diagram V₀ E₀} [Fintype V] {G : SimpleGraph V}
  [Fintype B] [Nonempty E] [Fintype Y]

theorem Ports.install_draw (T : R.Trial)
    (W : Series T.D (levels (Fintype.card X)) R.M) (σ : Grid X E R.b)
    (hσ : ¬T.crowded W (C.jobs T H) C.radius σ)
    (htree : TreeList R.graph R.trees R.W) (U : R.Pins) (K : R.Collars)
    (hδ : Coarse.delta R.b ≤ R.Δ) {axis : C.Axes} (g : Stops axis (S.roads P H))
    (A : Augmentation G R.graph) (hs : G.Connected)
    (ha : ∀ x y, G.Adj x y → R.graph.Adj (A.inc x) (A.inc y))
    (hc : ∀ x, ∃ j, gd R.graph (R.anchor j) x ≤ R.Δ*R.D)
    (B₀ : Linkage (S.roads P H) H₀ Y F)
    {h p : ℕ} (hV : 2 ≤ Fintype.card V) (hu : Fintype.card X ≤ Fintype.card V + h)
    (hb : R.b ≤ h) (hd : R.Δ ≤ h) (he : Fintype.card E ≤ h) (ht : Fintype.card B ≤ h)
    (hx : R.auxiliary.card ≤ h) (hW : R.W ≤ h * levels (Fintype.card X)^p) :
    ∃ (D : C.Choice T H W σ) (Z : E → Course X),
      Skeleton D (S.roads P H) Z ∧
      InstalledOn (R := R) H₀ F A Z
        (Polylog.factor h p * R.D * Real.log (2*(Fintype.card V:ℝ))^(p+28)) := by
  obtain ⟨D,a⟩ := N.ready H htree U K S.has_aux hσ
  obtain ⟨Z,sk,_,_,hp⟩ := a.layout U K (S.roads P H) (road_fits D U g)
    (inverse_of_tracks axis D P U a.placed.toCompatible hδ) A hs ha hc
    (f := id) (back := id) (fun _ => rfl) (fun _ _ => False) hV hu hb hd he ht hx hW
  rw [reinsert_identity] at hp
  exact ⟨D,Z,sk,B₀.install A hs sk hp⟩

end Scheme.Catalogue.Junctions
end KiwiLean.R412.Routing
