import KiwiLean.R412.RoutedLayout

/-!
# R412 §8: reinsert unused arcs and the other halves of cuts

The old network may have extra vertices inserted around it. Any chosen
list of new connections with sufficiently large lengths preserves all
used shortest distances. To preserve non-contraction and the upper
bound it already suffices to make each new length the source cardinality.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Routing
open Markers

variable {X Y V E : Type*} {H : Net X} {f : X → Y} {r : Y → X} {J : Y → Y → Prop}
    {L : ℕ} {u v : Y} {x y : X}

def reinsert (H : Net X) (f : X → Y) (J : Y → Y → Prop) (L : ℕ) : Net Y :=
  fun u v n => (∃ x y, f x = u ∧ f y = v ∧ H x y n) ∨ (J u v ∧ n = L)

theorem reinsert_old (f : X → Y) (J : Y → Y → Prop) (L : ℕ)
    {n : ℕ} (h : H x y n) : reinsert H f J L (f x) (f y) n :=
  .inl ⟨x,y,rfl,rfl,h⟩

theorem reinsert_positive (f : X → Y) (J : Y → Y → Prop) (hL : 0 < L)
    (hh : Positive H) : Positive (reinsert H f J L) := by
  rintro a b n (⟨x,y,_,_,hp⟩|⟨_,rfl⟩)
  · exact hh hp
  · exact hL

theorem project_short (hr : Function.LeftInverse r f) {n : ℕ}
    (h : Walk (reinsert H f J L) u v n) (hn : n < L) :
    Walk H (r u) (r v) n := by
  induction h with
  | stay => exact .stay _
  | step hs =>
    rcases hs with ⟨x,y,rfl,rfl,hxy⟩|⟨_,rfl⟩
    · rw [hr x,hr y]
      exact .step hxy
    · exact (lt_irrefl _ hn).elim
  | rev _ ih => exact .rev (ih hn)
  | join _ _ ih ih' => exact .join (ih (by omega)) (ih' (by omega))

theorem reinsert_distance (hr : Function.LeftInverse r f)
    (J : Y → Y → Prop) {t : ℝ} (h : Within H x y t) (hL : distance H x y < L) :
    distance (reinsert H f J L) (f x) (f y) = distance H x y := by
  have he : {n | Walk H x y n}.Nonempty := by
    obtain ⟨n,hw,_⟩ := h
    exact ⟨n,hw⟩
  have hm : Within H x y (distance H x y) := ⟨_,Nat.sInf_mem he,le_rfl⟩
  obtain ⟨n,hw,hn⟩ := hm.map f (fun _ _ _ => reinsert_old f J L)
  let A := {k | Walk (reinsert H f J L) (f x) (f y) k}
  have hub : sInf A ≤ distance H x y :=
    (Nat.sInf_le (s := A) hw).trans (Nat.cast_le.mp hn)
  have hlo := project_short hr (n := sInf A) (H := H) (J := J) (u := f x) (v := f y)
    (Nat.sInf_mem (s := A) ⟨n,hw⟩) (hub.trans_lt hL)
  rw [hr x,hr y] at hlo
  exact le_antisymm hub (Nat.sInf_le (s := {n | Walk H x y n}) hlo)

variable {S : SimpleGraph V} {G : SimpleGraph X} {U T K : ℝ} {C : E → Course X}

/-- Positive lengths and distortion after reinsertion, using an explicit
integer length for every new arc. In particular cycles cause no shortcut. -/
theorem completed_layout [Fintype V] (A : Augmentation S G) (hs : S.Connected)
    (hg : G.Connected) (R : RoutingData G C U T K) (hU : 0 < U)
    (hT : 0 ≤ T) (hK : 0 ≤ K) (b : ℕ)
    (hj : ∀ x y, S.Adj x y → ∃ m ≤ b, Across C U (A.inc x) (A.inc y) m)
    (hr : Function.LeftInverse r f) (J : Y → Y → Prop) :
    let N := reinsert (layout G C) f J (Fintype.card V)
    Positive N ∧ Function.Injective (f ∘ A.inc) ∧
    ∀ x y, gd S x y ≤ distance N (f (A.inc x)) (f (A.inc y)) ∧
      (distance N (f (A.inc x)) (f (A.inc y)) : ℝ) ≤ b * (4*K+3*T) * gd S x y := by
  have hL : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hs.nonempty
  have hl : Lower (reinsert (layout G C) f J (Fintype.card V)) S (A.back ∘ r) := by
    rintro u v n (⟨x,y,rfl,rfl,hxy⟩|⟨_,rfl⟩)
    · simp only [Function.comp_apply,hr x,hr y]
      exact lower_layout A hs hg C hxy
    · obtain ⟨p,hp⟩ := hs.exists_walk_length_eq_dist (A.back (r u)) (A.back (r v))
      exact Nat.cast_le.mpr (hp ▸ ((p.isPath_of_length_eq_dist hp).length_lt).le)
  refine ⟨reinsert_positive f J hL (positive_layout hg R.distinct),
    metric_embedding hs (f ∘ A.inc) (A.back ∘ r) (fun x => ?_) hl ?_⟩
  · exact congrArg A.back (hr (A.inc x)) |>.trans (A.left x)
  intro x y he
  obtain ⟨m,hm,hp⟩ := hj _ _ he
  have hh := (R.across hU hT hK hp).map f
    (fun _ _ _ => reinsert_old f J (Fintype.card V))
  exact hh.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity))

end KiwiLean.R412.Routing
