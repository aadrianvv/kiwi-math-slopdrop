import KiwiLean.R412.RoadLayout
import KiwiLean.R412.GreedyCompleted
import KiwiLean.R412.CatalogueTemporary

/-!
# R412: the installed orders coincide with the greedy road lists

Only the rational display, the vertex list, the road-end data and
the scale are used in forming bins. In particular a terminal road
does not require a fictitious right boundary point.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 1300000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme.Catalogue.Junctions
open Adaptive Bump Perturbation Perturbation.Exact Markers

variable {X J I V Q : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
  {C : R.Catalogue} {N : C.Junctions}
  [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
  {T : R.Trial} {H : R.LocalTests} {W : Series T.D (levels (Fintype.card X)) R.M}
  {σ : Grid X E R.b} (D : C.Choice T H W σ)

variable [Fintype V] [Fintype B] {D} {S : SimpleGraph V}

theorem Ready.greedy_layout (a : N.Ready D) (U : R.Pins) (K : R.Collars)
    (P : ∀ e, N.Road e) (hP : ∀ e, (P e).Fits D) (hi : Inverse D N)
    {Z : Display X E} (hz : Z.Depicts (N.table D))
    {l : List X} (hl : ∀ x, x ∈ l) {u : ℚ} (hu₀ : (u:ℝ) = R.U)
    (A : Augmentation S R.graph) (hs : S.Connected)
    (ha : ∀ x y, S.Adj x y → R.graph.Adj (A.inc x) (A.inc y))
    (hc : ∀ x, ∃ j, gd R.graph (R.anchor j) x ≤ R.Δ*R.D)
    {f : X → Q} {back : Q → X} (hr : Function.LeftInverse back f) (extra : Q → Q → Prop)
    {h p : ℕ} (hV : 2 ≤ Fintype.card V) (hu : Fintype.card X ≤ Fintype.card V + h)
    (hb : R.b ≤ h) (hd : R.Δ ≤ h) (he : Fintype.card E ≤ h) (ht : Fintype.card B ≤ h)
    (hx : R.auxiliary.card ≤ h) (hW : R.W ≤ h * levels (Fintype.card X)^p) :

    ∃ Y : E → Course X, Skeleton D P Y ∧
      (∀ e, (Y e).order =
        (Lane.ofDisplay Z l u e (R.ruler e).left (R.ruler e).right
          (P e).internal).greedy R.graph.dist) ∧
      let F := reinsert (Routing.layout R.graph Y) f extra (Fintype.card V)
      Positive F ∧ Function.Injective (f ∘ A.inc) ∧
      ∀ x y, gd S x y ≤ distance F (f (A.inc x)) (f (A.inc y)) ∧
        (distance F (f (A.inc x)) (f (A.inc y)) : ℝ) ≤
          2*Polylog.factor h p * R.D * Real.log (2*(Fintype.card V:ℝ))^(p+28) * gd S x y := by
  let V₀ (e : E) := (hP e).course
  have hc' : (N.table D).Copies V₀ := Road.copies P hP
  have hl₀ (e : E) : (V₀ e).Local R.graph R.U ((R.Δ:ℝ)*R.D) :=
    fun x hx y hy => hi e x y (((hP e).mem x).mp hx) (((hP e).mem y).mp hy)
  have hj (x y : V) (hxy : S.Adj x y) :
      ∃ m ≤ R.b, Across V₀ R.U (A.inc x) (A.inc y) m :=
    a.across hc' (ha x y hxy)
  let L := fun e => Lane.ofDisplay Z l u e (R.ruler e).left (R.ruler e).right (P e).internal
  have hm (e : E) : (L e).Models (V₀ e) := by
    have hh := Lane.ofDisplay_models hz hl u e (R.ruler e).left (R.ruler e).right
      (P e).internal (N.mem_occupied e D) ((P e).ends (hP e)) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    rw [hu₀] at hh
    exact hh
  obtain ⟨Y,hY,he',hy⟩ := Tours.greedy_completed a.tours A hs H.connected hc V₀ L hm
    (fun e x => ((hP e).mem x).mp) (fun _ _ _ => rfl)
    (fun e => (hP e).binned) (fun e => Classical.choice ((hP e).traversal a U K))
    hl₀ (fun e => (hP e).nodup) hj hr extra hV hu
    (by exact_mod_cast T.O.one) hb H.delta hd he ht hx hW C.count
  exact ⟨Y,skeleton D P Y a.placed.toCompatible hP hY,he',hy⟩

#print axioms Ready.greedy_layout
end KiwiLean.R412.Routing.Scheme.Catalogue.Junctions
