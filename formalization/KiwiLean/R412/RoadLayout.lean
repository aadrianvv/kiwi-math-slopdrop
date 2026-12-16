import KiwiLean.R412.RoadTopology
import KiwiLean.R412.SchemeCompleted

/-!
# R412: the polylogarithmic layout from the accepted temporary table

Build the actual courses, then install the tours and add the extra
arcs. The only post-rounding hypotheses are the fit to nominal
internal edges and the same-edge inverse bound. The output retains
the oriented skeleton, for use by a separate host-topology argument.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme.Catalogue.Junctions
open Adaptive Bump Perturbation Markers

variable {X J I V Q : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
  {C : R.Catalogue} {N : C.Junctions}
  [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
  {T : R.Trial} {H : R.LocalTests} {W : Series T.D (levels (Fintype.card X)) R.M}
  {σ : Grid X E R.b} (D : C.Choice T H W σ)

def Inverse (N : C.Junctions) :=
  ∀ e x y, (N.table D).onEdge e x → (N.table D).onEdge e y →
    |(N.table D).pos e x - (N.table D).pos e y| ≤ 100*R.U → gd R.graph x y ≤ R.Δ*R.D

variable [Fintype V] [Fintype B] {D} {S : SimpleGraph V}

theorem Ready.layout (a : N.Ready D) (U : R.Pins) (K : R.Collars)
    (P : ∀ e, N.Road e) (hP : ∀ e, (P e).Fits D) (hi : Inverse D N)
    (A : Augmentation S R.graph) (hs : S.Connected)
    (ha : ∀ x y, S.Adj x y → R.graph.Adj (A.inc x) (A.inc y))
    (hc : ∀ x, ∃ j, gd R.graph (R.anchor j) x ≤ R.Δ*R.D)
    {f : X → Q} {back : Q → X} (hr : Function.LeftInverse back f) (extra : Q → Q → Prop)
    {h p : ℕ} (hV : 2 ≤ Fintype.card V) (hu : Fintype.card X ≤ Fintype.card V + h)
    (hb : R.b ≤ h) (hd : R.Δ ≤ h) (he : Fintype.card E ≤ h) (ht : Fintype.card B ≤ h)
    (hx : R.auxiliary.card ≤ h) (hW : R.W ≤ h * levels (Fintype.card X)^p) :
    ∃ Z : E → Course X, Skeleton D P Z ∧
      let F := reinsert (Routing.layout R.graph Z) f extra (Fintype.card V)
      Positive F ∧ Function.Injective (f ∘ A.inc) ∧
      ∀ x y, gd S x y ≤ distance F (f (A.inc x)) (f (A.inc y)) ∧
        (distance F (f (A.inc x)) (f (A.inc y)) : ℝ) ≤
          Polylog.factor h p * R.D * Real.log (2*(Fintype.card V:ℝ))^(p+28) * gd S x y := by
  let V₀ (e : E) := (hP e).course
  have hc' : (N.table D).Copies V₀ := Road.copies P hP
  have hl (e : E) : (V₀ e).Local R.graph R.U ((R.Δ:ℝ)*R.D) :=
    fun x hx y hy => hi e x y (((hP e).mem x).mp hx) (((hP e).mem y).mp hy)
  have hj (x y : V) (hxy : S.Adj x y) :
      ∃ m ≤ R.b, Across V₀ R.U (A.inc x) (A.inc y) m :=
    a.across hc' (ha x y hxy)
  obtain ⟨Z,hZ,hz⟩ := Tours.completed a.tours A hs H.connected hc V₀
    (fun e x => ((hP e).mem x).mp) (fun _ _ _ => rfl)
    (fun e => (hP e).binned) (fun e => Classical.choice ((hP e).traversal a U K))
    hl (fun e => (hP e).nodup) hj hr extra hV hu
    (by exact_mod_cast T.O.one) hb H.delta hd he ht hx hW C.count
  exact ⟨Z,skeleton D P Z a.placed.toCompatible hP hZ,hz⟩

end KiwiLean.R412.Routing.Scheme.Catalogue.Junctions
