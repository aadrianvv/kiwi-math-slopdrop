import KiwiLean.R412.BinTraversal

/-!
# R412 §8: noncontracting final layout on the ordered host courses

Each source edge has a short itinerary through the temporary host,
allowing ties and arbitrary junction choices. This theorem replaces the
temporary positions with consecutive positive graph-distance gaps and
proves an explicit global distortion guarantee for the resulting
shortest-path metric. The source may have pendant auxiliary vertices;
all distortion assertions concern the original source.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Routing
open Markers

variable {X V E : Type*} {G : SimpleGraph X} {S : SimpleGraph V} {U T K : ℝ}

/-- Retraction for the augmented source graph. The projection of a
pendant edge is constant. -/
structure Augmentation (S : SimpleGraph V) (G : SimpleGraph X) where
  inc : V → X
  back : X → V
  left : Function.LeftInverse back inc
  step : ∀ x y, G.Adj x y → back x = back y ∨ S.Adj (back x) (back y)

theorem Augmentation.nonexpanding (A : Augmentation S G) (hs : S.Connected)
    (hg : G.Connected) (x y : X) : gd S (A.back x) (A.back y) ≤ gd G x y := by
  obtain ⟨p,hp⟩ := hg.exists_walk_length_eq_dist x y
  have hh : gd S (A.back x) (A.back y) ≤ p.length := by
    clear hp
    induction p with
    | nil => simp
    | @cons u v z huv p ih =>
      have h : gd S (A.back u) (A.back v) ≤ 1 := by
        rcases A.step u v huv with he|he
        · simp [he]
        · exact (gd_adj he).le
      rw [SimpleGraph.Walk.length_cons,Nat.cast_succ,add_comm]
      exact (gd_tri hs _ _ _).trans (add_le_add h ih)
  rw [hp] at hh
  exact hh

def layout (G : SimpleGraph X) (C : E → Course X) : Net X :=
  fun x y d => ∃ e, [x,y] <:+: (C e).order ∧ d = G.dist x y

theorem installed (G : SimpleGraph X) (C : E → Course X) (e : E) :
    Installed (layout G C) G (C e).order :=
  fun _ _ h => ⟨e,h,rfl⟩

theorem positive_layout (hg : G.Connected) {C : E → Course X}
    (hn : ∀ e, (C e).order.Nodup) : Positive (layout G C) := by
  rintro x y n ⟨e,he,rfl⟩
  have hne : x ≠ y := by
    intro hh
    subst y
    exact List.nodup_iff_sublist.mp (hn e) x he.sublist
  exact (hg x y).pos_dist_of_ne hne

theorem lower_layout (A : Augmentation S G) (hs : S.Connected)
    (hg : G.Connected) (C : E → Course X) : Lower (layout G C) S A.back := by
  rintro x y n ⟨e,_,rfl⟩
  exact A.nonexpanding hs hg x y

/-- A temporary itinerary in at most b segments; each may be traversed
in either direction. A shared endpoint can be charged on both courses. -/
inductive Across (C : E → Course X) (U : ℝ) : X → X → ℕ → Prop
  | stay (x) : Across C U x x 0
  | segment {x y z m} (e : E) (hx : x ∈ (C e).order) (hy : y ∈ (C e).order)
      (jump : |(C e).pos x - (C e).pos y| ≤ U) (rest : Across C U y z m) :
      Across C U x z (m+1)

structure RoutingData (G : SimpleGraph X) (C : E → Course X) (U T K : ℝ) where
  binned : ∀ e, (C e).Binned U
  crossed : ∀ e, (C e).Traversal U
  inverse : ∀ e, (C e).Local G U T
  tour : ∀ e i, i < (C e).n → variation G ((C e).group i) ≤ K
  distinct : ∀ e, (C e).order.Nodup

variable {C : E → Course X}

theorem RoutingData.across (R : RoutingData G C U T K)
    (hU : 0 < U) (hT : 0 ≤ T) (hK : 0 ≤ K) {x y : X} {m : ℕ} (p : Across C U x y m) :
    Within (layout G C) x y (m * (4*K+3*T)) := by
  induction p with
  | stay => exact Within.stay (by simp) _
  | segment e hx hy hj _ ih =>
    have hh := (R.binned e).routed_jump (R.crossed e) hU hK hT
      (installed G C e) (R.tour e) (R.inverse e) hx hy hj
    exact (hh.add ih).mono (by rw [Nat.cast_succ,add_mul,one_mul,add_comm])

theorem routed_layout (A : Augmentation S G) (hs : S.Connected) (hg : G.Connected)
    (R : RoutingData G C U T K) (hU : 0 < U) (hT : 0 ≤ T) (hK : 0 ≤ K) (b : ℕ)
    (hj : ∀ x y, S.Adj x y → ∃ m ≤ b, Across C U (A.inc x) (A.inc y) m) :
    Positive (layout G C) ∧ Function.Injective A.inc ∧
    ∀ x y, gd S x y ≤ distance (layout G C) (A.inc x) (A.inc y) ∧
      (distance (layout G C) (A.inc x) (A.inc y) : ℝ) ≤ b * (4*K+3*T) * gd S x y := by
  refine ⟨positive_layout hg R.distinct,
    metric_embedding hs A.inc A.back A.left (lower_layout A hs hg C) ?_⟩
  intro x y he
  obtain ⟨m,hm,hp⟩ := hj _ _ he
  exact (R.across hU hT hK hp).mono
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity))

end KiwiLean.R412.Routing
