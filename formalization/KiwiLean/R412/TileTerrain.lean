import KiwiLean.R412.TileAlignment

/-!
# R412: the stamped auxiliary graph as a finite terrain

The mixed-ball hypothesis is supplied by the actual forced
collars, including their auxiliary exclusion. A single set of
labels is used for the trial atlas and every finite halo.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

namespace Diagram.Posts

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {G : SimpleGraph X}
  {F : Interpolation G Y} {D : ℝ} {e : E} {x y : X}
  {S : Finset E} {J : ℝ} {R : H.Readout O p F D}
  {h i : ℕ} {T : Host Z E} {z : V ⊕ ↥(H.deleted O.length S) → Z}
  {B : H.Bent O S h T (fun x => z (.inl x))}
  {M : ∀ l : Long S, R.Marks l.val J}
  {W : Owners M B}
  {L : H.Fold O.length S h T (fun x => z (.inl x))}
  {hj : 10*((h:ℝ)+1)*D ≤ J}

namespace Placed

variable (P : Placed W L hj)

variable [Fintype E] {d r : ℝ} (hc : H.Whole)
  (hd : 100*D ≤ d) (hj' : d+1 ≤ 500*J)
  (hv : ∀ x y, dist (W.embedding.send x) (W.embedding.send y) ≤ 5 → gd W.source x y ≤ d)

variable {tag : X ⊕ H.Pegs O.length S → Tripling.Cluster (H.Bases S) (Long S)}

include hc in
theorem mixed (ht : ((H.shades S).tests M).Passes W.source D tag)
    (hr : 0 ≤ r) (hu : 3*(r+1)+200*D ≤ 500*J)
    (a : X ⊕ H.Pegs O.length S) :
    (∀ x, gd W.source a x ≤ r+1 → tag x = tag a) ∨
      ∃ f ∉ Incisions.intact S, ∀ x, gd W.source a x ≤ r+1 →
        (∃ t ∈ Set.Ioo 0 (P.target.length f), W.embedding.send x = P.target.atPos f t) ∧
        ∀ u, r+1 < gd W.source x (.inr u) := by
  rcases (H.shades S).single_collar M W hc ht (show 0 ≤ r+1 by linarith) hu a with
    hh|⟨l,k,_,h₁,h₂,_⟩
  · exact .inl hh
  refine .inr ⟨.inr (l,k),long_tile _,?_⟩
  intro x hx
  refine ⟨?_,h₂ _ hx⟩
  obtain ⟨y,rfl,hy⟩ := old_in_band (W := W) hc l k
    ((h₁ _ hx).trans (by linarith [R.positive]))
  exact ⟨_,P.in_tile l k y hy,P.at_local l k y hy⟩

def terrain [Nonempty E]
    (hd' : 1 ≤ d) (hr : 4*d ≤ r) (hu : 3*(r+1)+200*D ≤ 500*J)
    (ht : ((H.shades S).tests M).Passes W.source D tag)
    (hp : ∀ a, tag (.inr a) = (H.shades S).peg a)
    (ha : ∀ x, (∀ s, 10*D < gd W.source (((H.shades S).tests M).mark s) x) →
      tag x = (H.shades S).table M x)
    (hb : ∀ s x, ((H.shades S).tests M).collar W.source D s x →
        tag x = ((H.shades S).tests M).sides s (((H.shades S).tests M).sign W.source s x)) :
    (graph H O.length S).Terrain (Incisions.intact S)
      (Tripling.Cluster (H.Bases S) (Long S)) P.target W.embedding d r :=
  P.stamps.terrain tag d r W.connected hd' hr hp hv
    (P.fits hc hd hj' hv ha hb) (P.mixed hc ht (by linarith) hu)

end Placed
end Diagram.Posts
end KiwiLean.R412.Routing
