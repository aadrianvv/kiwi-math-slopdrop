import KiwiLean.R412.TileBand
import KiwiLean.R412.StampTerrain

/-!
# R412: the propagated and physical labellings agree

The folded graph and the old graph readings have identical
raw colours in the large marked balls. Elsewhere both colours
are locally constant on graph edges. Thus one known auxiliary
colour propagates the equality everywhere on the connected
augmented graph. Only the small deliberate corrections remain.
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

include hc in
theorem old_in_band (l : Long S) (k : Fin 3) {y : X ⊕ H.Pegs O.length S}
    (hy : gd W.source ((H.shades S).tests M |>.mark (l,k)) y ≤ 500*J) :
    ∃ x : X, y = .inl x ∧ gd G ((M l).mark (throat k)) x ≤ 500*J := by
  rcases y with y|a
  · rw [(H.shades S).at_old M W] at hy
    exact ⟨y,rfl,hy⟩
  exact ((W.far hc l k a).not_ge hy).elim

include hc hd hj' hv in
theorem raw_all [Nonempty E] (y : X ⊕ H.Pegs O.length S) :
    (H.shades S).table M y = P.stamps.stamp (W.embedding.send y) := by
  obtain ⟨e⟩ := ‹Nonempty E›
  have hn : Nonempty (Cells S) := by
    by_cases h : e ∈ S
    · exact ⟨.inl ⟨e,h⟩⟩
    exact ⟨.inr (⟨e,h⟩,0)⟩
  let u : H.Pegs O.length S := .inl (.inl (H.src e))
  have hb : (H.shades S).table M (.inr u) = P.stamps.stamp (W.embedding.send (.inr u)) :=
    (P.stamps.stamp_port (Posts.connected hc _ _) u).symm
  have ht (x : X ⊕ H.Pegs O.length S) (f : Cells S) (hf : f ∉ Incisions.intact S)
      (hx : gd W.source x (P.stamps.mark f) ≤ d+1) (_ : -1 < gd W.source x (P.stamps.mark f)) :
      (H.shades S).table M x = P.stamps.stamp (W.embedding.send x) := by
    obtain ⟨⟨l,k⟩,rfl⟩ := outside_intact hf
    rw [gd_sym] at hx
    obtain ⟨u,rfl,hu⟩ := old_in_band (W := W) hc l k (hx.trans hj')
    exact P.raw_stamp _ _ _ hu
  refine P.stamps.agreement ((H.shades S).table M) W.connected (.inr u) hb ht hv ?_
    (by linarith [R.positive]) y ?_
  · intro x z hh hne
    obtain ⟨s,_,h₁⟩ := (H.shades S).crossing M W hc x z hh hne
    exact ⟨.inr s,long_tile s,by rw [gd_sym]; exact (show
      gd W.source (((H.shades S).tests M).mark s) z ≤ 100*D from h₁).trans hd⟩
  intro f _
  unfold gd
  linarith [Nat.cast_nonneg (α := ℝ) (W.source.dist y (P.stamps.mark f))]

variable {tag : X ⊕ H.Pegs O.length S → Tripling.Cluster (H.Bases S) (Long S)}

include hc hd hj' hv in
theorem fits [Nonempty E]
    (ha : ∀ x, (∀ s, 10*D < gd W.source (((H.shades S).tests M).mark s) x) →
      tag x = (H.shades S).table M x)
    (hb : ∀ s x, ((H.shades S).tests M).collar W.source D s x →
        tag x = ((H.shades S).tests M).sides s (((H.shades S).tests M).sign W.source s x))
    (y : X ⊕ H.Pegs O.length S) : P.stamps.fits tag d y := by
  by_cases hn : ∀ s, 10*D < gd W.source (((H.shades S).tests M).mark s) y
  · exact .inl ((ha y hn).trans (P.raw_all hc hd hj' hv y))
  push Not at hn
  obtain ⟨⟨l,k⟩,hy⟩ := hn
  obtain ⟨x,rfl,hx⟩ := old_in_band (W := W) hc l k
    (hy.trans (by linarith [R.positive]))
  refine .inr ⟨.inr (l,k),long_tile _,_,P.in_tile l k x hx,P.at_local l k x hx,?_,?_⟩
  · rw [hb (l,k) _ (show gd W.source (((H.shades S).tests M).mark (l,k)) (.inl x) ≤ 100*D
      from by linarith [R.positive])]
    generalize ((H.shades S).tests M).sign W.source (l,k) (.inl x) = b
    cases b
    · exact .inl (tile_port H O S (l,k)).1
    exact .inr (tile_port H O S (l,k)).2
  rw [gd_sym]
  exact hy.trans (by linarith [R.positive])

end Placed
end Diagram.Posts
end KiwiLean.R412.Routing
