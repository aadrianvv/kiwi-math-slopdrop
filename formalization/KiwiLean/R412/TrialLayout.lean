import KiwiLean.R412.RoadFit

/-!
# R412: the complete post-trial bound from static checks

Supply only the topology and observable geodesic checks. There
are no course, score, position, order or inverse hypotheses.
The finite grid has rejection mass at most one half, expected
draws at most two, and every passing draw admits the complete
layout, including arbitrary reinserted arcs of source-size cost.
The output retains the incidence skeleton; realizing the original
host topology is a separate step.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme.Catalogue.Junctions
open Adaptive Bump Perturbation PrivateGrid Markers

variable {X J I V Q : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
  {C : R.Catalogue} (N : C.Junctions)

structure Ports where
  internal : E → Bool
  start : ∀ e, N.onPort e (R.ruler e).left
  finish : ∀ e, internal e = true → N.onPort e (R.ruler e).right ∧
    (R.ruler e).left ≠ (R.ruler e).right
  only : ∀ e x, N.onPort e x → x = (R.ruler e).left ∨ internal e = true ∧ x = (R.ruler e).right

variable {N} (S : N.Ports)
  [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
  (P : R.Tracks) (H : R.LocalTests)

def Ports.roads (e : E) : N.Road e where
  internal := S.internal e
  start := S.start e
  bridge h := ⟨P.passage H (S.start e) (S.finish e h).1,(S.finish e h).2⟩
  ports := S.only e

omit [Fintype X] [Fintype J] [Fintype I] [Nonempty I] [Fintype E] [DecidableEq L] in
include S in
theorem Ports.has_aux [Nonempty E] : ∃ u, R.aux u := by
  obtain ⟨e⟩ := ‹Nonempty E›
  obtain ⟨c,v,hv,_⟩ := S.start e
  exact ⟨_,N.aux c v hv⟩

variable [Fintype V] [Fintype B] [Nonempty E] {G : SimpleGraph V}

theorem Ports.trial_layout (T : R.Trial)
    (htree : TreeList R.graph R.trees R.W) (U : R.Pins) (K : R.Collars)
    (hδ : Coarse.delta R.b ≤ R.Δ) {axis : C.Axes} (g : Stops axis (S.roads P H))
    (A : Augmentation G R.graph) (hs : G.Connected)
    (ha : ∀ x y, G.Adj x y → R.graph.Adj (A.inc x) (A.inc y))
    (hc : ∀ x, ∃ j, gd R.graph (R.anchor j) x ≤ R.Δ*R.D)
    {f : X → Q} {back : Q → X} (hr : Function.LeftInverse back f) (extra : Q → Q → Prop)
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
        let F := reinsert (Routing.layout R.graph Z) f extra (Fintype.card V)
        Positive F ∧ Function.Injective (f ∘ A.inc) ∧
        ∀ x y, gd G x y ≤ distance F (f (A.inc x)) (f (A.inc y)) ∧
          (distance F (f (A.inc x)) (f (A.inc y)) : ℝ) ≤
            Polylog.factor h p * R.D * Real.log (2*(Fintype.card V:ℝ))^(p+28) * gd G x y := by
  obtain ⟨W⟩ := T.partitions H
  obtain ⟨h₁,h₂⟩ := T.assignment_grid H U W (C.jobs T H) C.radius C.radius_one
  obtain ⟨σ,hσ,_⟩ := T.grid_exists W (C.jobs T H) C.radius H U C.radius_one
  refine ⟨W,h₁,h₂,⟨σ,hσ⟩,fun τ hτ => ?_⟩
  obtain ⟨D,a⟩ := N.ready H htree U K S.has_aux hτ
  exact ⟨D,a.layout U K (S.roads P H) (road_fits D U g)
    (inverse_of_tracks axis D P U a.placed.toCompatible hδ) A hs ha hc hr extra
    hV hu hb hd he ht hx hW⟩

end KiwiLean.R412.Routing.Scheme.Catalogue.Junctions
