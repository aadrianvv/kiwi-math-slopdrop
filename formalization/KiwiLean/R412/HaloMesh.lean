import KiwiLean.R412.HaloMetric
import KiwiLean.R412.Interpolation

/-!
# R412: the half-edge mesh in a finite halo

A sample on the correct side is in the core unless it is in
the small sign-ambiguity region near the seam. At the first
such exception keep the preceding core sample. It is at most
2D from the seam, so it remains a valid comparison point for
the entire exceptional block, however many samples it contains.
The argument uses no nearest-point continuity or lift.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {X : Type*} {G : SimpleGraph X} {D R : ℝ} {a b x y z : X}

namespace halo

variable {Y : Type*} [MetricSpace Y] {s : ℝ} {C : Set X} (F : Interpolation G Y)
  (u : ℝ → Y) (lip : LipschitzWith 1 u)
  (hc : G.Connected) (hd : 0 < D) (hr : 4*D ≤ R)
  (hinv : ∀ x y, dist (F.send x) (F.send y) ≤ 5 → gd G x y ≤ D)

def catches (G : SimpleGraph X) (C : Set X) (D R : ℝ) (a b x : X) :=
  ∃ z ∈ C, (halo G C R).Reachable a z ∧
    (z = x ∨ (gd G z b ≤ 2*D ∧ gd G x b ≤ D))

include lip hinv in
theorem mesh_step {r t : ℝ} (h : |r-t| ≤ 1) (hx : dist (F.send x) (u r) ≤ 2)
    (hy : dist (F.send y) (u t) ≤ 2) : gd G x y ≤ D := by
  apply hinv
  have hh := lipschitzWith_iff_dist_le_mul.mp lip r t
  rw [NNReal.coe_one,one_mul,Real.dist_eq] at hh
  linarith [dist_triangle (F.send x) (u r) (F.send y),dist_triangle (u r) (u t) (F.send y),
    dist_comm (F.send y) (u t)]

include hc hd hr in
theorem catches.next (hp : catches G C D R a b x)
    (hy : y ∈ C ∨ gd G y b ≤ D) (hxy : gd G x y ≤ D) :
    catches G C D R a b y := by
  obtain ⟨z,hz,hz',hh⟩ := hp
  rcases hy with hy|hy
  · have hl : gd G z y ≤ R := by
      rcases hh with rfl|⟨h₁,h₂⟩
      · linarith
      linarith [gd_tri hc z b x,gd_tri hc z x y,gd_sym G b x]
    exact ⟨y,hy,hz'.trans (local_eq hc hz hl).1,.inl rfl⟩
  refine ⟨z,hz,hz',.inr ⟨?_,hy⟩⟩
  rcases hh with rfl|⟨h₁,_⟩
  · linarith [gd_tri hc z y b]
  exact h₁

include hc hd hr lip hinv in
theorem mesh (ha : a ∈ C) (h₀ : F.send a = u 0)
    (fill : ∀ t ∈ Set.Icc 0 s, ∃ y, dist (F.send y) (u t) ≤ 2 ∧
      (y ∈ C ∨ gd G y b ≤ D))
    {t : ℝ} (ht : t ∈ Set.Icc 0 s) (hx : dist (F.send x) (u t) ≤ 2)
    (hx' : x ∈ C ∨ gd G x b ≤ D) : catches G C D R a b x := by
  obtain ⟨n,hn⟩ := exists_nat_ge t
  induction n generalizing t x with
  | zero =>
    rw [Nat.cast_zero] at hn
    have he : catches G C D R a b a := ⟨a,ha,.refl _,.inl rfl⟩
    exact catches.next hc hd hr he hx' (mesh_step F u lip hinv
      (r := 0) (by exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.1]⟩)
      (by rw [h₀,dist_self]; norm_num) hx)
  | succ n ih =>
    let r := max 0 (t-1)
    have h₁ : 0 ≤ r := le_max_left _ _
    have h₂ : r ≤ t := max_le ht.1 (by linarith)
    have hu : r ∈ Set.Icc 0 s := ⟨h₁,h₂.trans ht.2⟩
    have hv : r ≤ n := by
      rw [Nat.cast_succ] at hn
      exact max_le (by positivity) (by linarith)
    obtain ⟨y,hy,hy'⟩ := fill r hu
    exact catches.next hc hd hr (ih hu hy hy' hv) hx' (mesh_step F u lip hinv
      (abs_le.mpr ⟨by linarith [show t-1 ≤ r from le_max_right _ _],by linarith⟩) hy hx)

include hc hd hr in
theorem catches.end_close (hp : catches G C D R a b x) (hy : y ∈ C)
    (he : x = y ∨ x = b ∧ gd G y b ≤ D) : (halo G C R).Reachable a y := by
  obtain ⟨z,hz,hz',hh⟩ := hp
  refine hz'.trans (local_eq hc hz ?_).1
  rcases he with rfl|⟨rfl,hb⟩ <;> rcases hh with rfl|⟨h₁,h₂⟩
  · rw [gd_self]; linarith
  · linarith [gd_tri hc z b x,gd_sym G b x]
  · linarith [gd_sym G z y]
  linarith [gd_tri hc z x y,gd_sym G x y]

end halo
end KiwiLean.R412.Routing
