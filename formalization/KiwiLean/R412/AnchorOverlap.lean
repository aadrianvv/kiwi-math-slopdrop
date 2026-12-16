import KiwiLean.R412.ForestMass
import KiwiLean.R412.AnchorPacking

/-!
# R412: the overlap of anchor balls

Sort anchors into path/tag classes. If the entire path is shorter
than the minimum gap, split its two endpoints into singleton classes.
This uses at most four classes per path. The only required lift
property is that short graph connections in the same class bound
the separation of the two arclength positions from above.
-/

set_option autoImplicit false
open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Threshold Markers

variable {X J P : Type*} {G : SimpleGraph X} {o : J → X} {R : ℕ} {D b Δ : ℝ}

structure AnchorClasses (G : SimpleGraph X) (o : J → X) (R : ℕ) (D : ℝ) (P : Type*) where
  group : J → P
  pos : J → ℝ
  sep : ∀ i j, group i = group j → i ≠ j → 32*D ≤ |pos i - pos j|
  short : ∀ i j, group i = group j → G.dist (o i) (o j) ≤ 6*R →
    |pos i - pos j| ≤ gd G (o i) (o j)

variable [Fintype J] (A : AnchorClasses G o R D P)

theorem AnchorClasses.count (hg : G.Connected) (hd : 0 < D) (hΔ : 1 ≤ Δ)
    (hr : (R:ℝ) = 100*Δ*D) (x : X) (p : P) :
    (((covering G o (3*R) x).filter fun j => A.group j = p).card:ℝ) ≤ 25*Δ := by
  let S := (covering G o (3*R) x).filter fun j => A.group j = p
  have hc (i j : J) (hi : i ∈ S) (hj : j ∈ S) : A.group i = A.group j :=
    (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have ht (i j : J) (hi : i ∈ S) (hj : j ∈ S) : |A.pos i-A.pos j| ≤ 6*R := by
    have hu := (mem_filter.mp (mem_filter.mp hi).1).2
    have hv := (mem_filter.mp (mem_filter.mp hj).1).2
    rw [SimpleGraph.dist_comm] at hv
    have := hg.dist_triangle (u := o i) (v := x) (w := o j)
    have h : G.dist (o i) (o j) ≤ 6*R := by omega
    exact (A.short i j (hc i j hi hj) h).trans (by unfold gd; exact_mod_cast h)
  change (S.card:ℝ) ≤ _
  rcases S.eq_empty_or_nonempty with h|hn
  · rw [h,card_empty,Nat.cast_zero]; linarith
  obtain ⟨i,hi,hl⟩ := S.exists_min_image A.pos hn
  obtain ⟨j,hj,hu⟩ := S.exists_max_image A.pos hn
  let f (z : ↥S) := A.pos z
  have he (u v : ↥S) (hne : u ≠ v) : 32*D ≤ |f u - f v| :=
    A.sep _ _ (hc _ _ u.property v.property) (fun h => hne (Subtype.ext h))
  have hs := spaced_card f (show 0 < 32*D by positivity) he univ (hl j hj)
    (fun z _ => ⟨hl z z.property,hu z z.property⟩)
  rw [card_univ,Fintype.card_coe] at hs
  have hw := (abs_le.mp (ht j i hj hi)).2
  rw [hr] at hw
  apply le_of_mul_le_mul_right _ hd
  nlinarith [mul_le_mul_of_nonneg_right hΔ hd.le]

include A in
theorem AnchorClasses.overlap [Fintype P]
    (hg : G.Connected) (hd : 0 < D) (hΔ : 1 ≤ Δ)
    (hr : (R:ℝ) = 100*Δ*D) (hb : (Fintype.card P:ℝ) ≤ 4*b) (x : X) :
    ((covering G o (3*R) x).card:ℝ) ≤ 100*b*Δ := by
  let S := covering G o (3*R) x
  have he : (S.card:ℝ) = ∑ _j ∈ S, (1:ℝ) := by simp
  rw [he,← sum_fiberwise S A.group (fun _ => (1:ℝ))]
  refine (sum_le_sum (g := fun _ => 25*Δ) (fun p _ => ?_)).trans ?_
  · simpa only [sum_const,nsmul_eq_mul,mul_one] using A.count hg hd hΔ hr x p
  · rw [sum_const,card_univ,nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ Δ by linarith)]

end KiwiLean.R412.Routing
