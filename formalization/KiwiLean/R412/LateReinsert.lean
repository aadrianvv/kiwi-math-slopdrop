import KiwiLean.R412.Reinsertion

/-!
# R412: the reinsertion pattern can be chosen after the ordering

The new terminal edge starts at the last vertex of a course,
which is not known in advance. Work with the bare output first.
For a source edge, the lower bound of one implies that the
shortest old distance is attained, then reuse the old itinerary.
New arcs all have source-size cost. Thus we may choose them after
seeing the order, with exactly the same distortion guarantee.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Markers

variable {V X E Y : Type*} {S : SimpleGraph V} {G : SimpleGraph X}

theorem reinsert_identity (H : Net X) (n : ℕ) :
    reinsert H id (fun _ _ => False) n = H := by
  funext x y k
  simp [reinsert]

theorem attained {H : Net Y} {x y : Y} (h : 0 < distance H x y) :
    Walk H x y (distance H x y) := by
  unfold distance at h ⊢
  apply Nat.sInf_mem
  by_contra hn
  rw [Set.not_nonempty_iff_eq_empty.mp hn,Nat.sInf_empty] at h
  exact h.false

theorem late_reinsertion [Fintype V] (A : Augmentation S G) (hs : S.Connected)
    (hg : G.Connected) {Z : E → Course X}
    (hn : ∀ e, (Z e).order.Nodup)
    {k : ℝ} (hd : ∀ x y, gd S x y ≤ distance (layout G Z) (A.inc x) (A.inc y) ∧
      (distance (layout G Z) (A.inc x) (A.inc y) : ℝ) ≤ k * gd S x y)
    (extra : X ⊕ Y → X ⊕ Y → Prop) :
    let F := reinsert (layout G Z) Sum.inl extra (Fintype.card V)
    let f := (Sum.inl : X → X ⊕ Y) ∘ A.inc
    Positive F ∧ Function.Injective f ∧
      ∀ x y, gd S x y ≤ distance F (f x) (f y) ∧ (distance F (f x) (f y) : ℝ) ≤ k * gd S x y := by
  obtain ⟨v⟩ := hs.nonempty
  let r : X ⊕ Y → X := Sum.elim id (fun _ => A.inc v)
  let F := reinsert (layout G Z) Sum.inl extra (Fintype.card V)
  have hlo : Lower F S (A.back ∘ r) := by
    rintro u w d (⟨x,y,rfl,rfl,hxy⟩|⟨_,rfl⟩)
    · exact lower_layout A hs hg Z hxy
    obtain ⟨p,hp⟩ := hs.exists_walk_length_eq_dist (A.back (r u)) (A.back (r w))
    exact Nat.cast_le.mpr (hp ▸ ((p.isPath_of_length_eq_dist hp).length_lt).le)
  refine ⟨reinsert_positive _ _ (Fintype.card_pos_iff.mpr hs.nonempty)
    (positive_layout hg hn),metric_embedding hs (Sum.inl ∘ A.inc) _ (fun x => A.left x) hlo ?_⟩
  intro x y he
  obtain ⟨h₁,h₂⟩ := hd x y
  rw [gd_adj he] at h₁ h₂
  rw [mul_one] at h₂
  have hw : Within (layout G Z) (A.inc x) (A.inc y) k :=
    ⟨_,attained (by exact_mod_cast (zero_lt_one.trans_le h₁)),h₂⟩
  exact hw.map Sum.inl (fun _ _ _ => reinsert_old _ _ _)

end KiwiLean.R412.Routing
