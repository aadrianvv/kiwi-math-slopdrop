import KiwiLean.R412.RecoveredAtlas
import KiwiLean.R412.BallTags

/-!
# R412: actual mixed balls see a single seam

Use the recovered graph labelling and the measured seam
separation. A mixed ball lies far from all auxiliary vertices.
Every source vertex there is an original sample in the forced
open interval, between the neighboring marks on either side.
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

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {G : SimpleGraph X}
  {F : Interpolation G Y} {D : ℝ} {e : E} {x y : X}

variable {C : Type*} {S : Finset E} {J : ℝ} {R : H.Readout O p F D}

namespace Shades

variable (A : H.Shades S C) (M : ∀ l : Long S, R.Marks l.val J)

variable {h i : ℕ} {T : Host Z E}
  {z : V ⊕ ↥(H.deleted O.length S) → Z}
  {B : H.Bent O S h T (fun x => z (.inl x))}
  (W : Posts.Owners M B)

variable [Fintype E] {tag : X ⊕ H.Pegs O.length S → Tripling.Cluster C (Long S)}

theorem single_collar (hc : H.Whole) (hv : (A.tests M).Passes W.source D tag)
    {r : ℝ} (hr : 0 ≤ r) (hd : 3*r+200*D ≤ 500*J) (a : X ⊕ H.Pegs O.length S) :
    (∀ x, gd W.source a x ≤ r → tag x = tag a) ∨
    ∃ l : Long S, ∃ k : Fin 3,
      (∀ x, gd W.source a x ≤ r → ∃ b, tag x = Tripling.side A.links (l,k) b) ∧
      (∀ x, gd W.source a x ≤ r →
        gd W.source (.inl ((M l).mark (Posts.throat k))) x ≤ 2*r+100*D) ∧
      (∀ x, gd W.source a x ≤ r → ∀ u, r < gd W.source x (.inr u)) ∧
      ∀ x, gd W.source a x ≤ r → ∃ y,
        x = .inl y ∧ R.edge y = l.val ∧ R.pos y ∈ Set.Ioo 0 (O.length l.val) ∧
        (∀ j < Posts.throat k, R.pos ((M l).mark j) < R.pos y) ∧
        (∀ j > Posts.throat k, R.pos y < R.pos ((M l).mark j)) := by
  have hs (l f : Tripling.Seam (Long S)) (hne : l ≠ f) :
      2*(r+100*D) < gd W.source ((A.tests M).mark l) ((A.tests M).mark f) := by
    change 2*(r+100*D) < gd W.source (.inl _) (.inl _)
    rw [gd,W.old_dist]
    exact lt_of_le_of_lt (by linarith : 2*(r+100*D) ≤ 500*J) (Posts.seams M l f hne)
  rcases (A.tests M).ball_tags W.connected hv hs a with h|⟨⟨l,k⟩,h₁,h₂,_⟩
  · exact .inl h
  have hf (x : X ⊕ H.Pegs O.length S) (hx : gd W.source a x ≤ r) (u : H.Pegs O.length S) :
      r < gd W.source x (.inr u) := by
    have hh : gd W.source (.inl ((M l).mark (Posts.throat k))) x ≤ 2*r+100*D := h₂ _ hx
    linarith [W.far hc l k u,R.positive,
      gd_tri W.connected (.inl ((M l).mark (Posts.throat k))) x (.inr u)]
  refine .inr ⟨l,k,h₁,h₂,hf,?_⟩
  rintro (x|u) hx
  · have hh := h₂ _ hx
    rw [A.at_old M W] at hh
    have hb : gd G ((M l).mark (Posts.throat k)) x ≤ 500*J := by linarith [R.positive]
    have he := (M l).open_ball _ hb
    refine ⟨x,rfl,he,?_,(M l).between _ hb⟩
    have hr' := R.distant_neighbor ((M l).remote _) hb
    have hu : R.Remote l.val x (2*D) :=
      fun u hu => lt_of_le_of_lt (by linarith [(M l).large,R.positive]) (hr' _ hu)
    have hpos := R.onEdge x
    have hi := R.image x
    rw [he] at hpos hi
    exact (R.lock hpos hu (by rw [hi,dist_self]; norm_num)).2.1
  have h := hf _ hx u
  rw [gd_self] at h
  exact (h.not_ge hr).elim

end Shades
end Diagram
end KiwiLean.R412.Routing
