import KiwiLean.R412.HairGraph
import KiwiLean.R412.Interpolation

/-!
# R412: actual unit-speed edges to auxiliary positions

A point of the used graph lies on an interpolated graph edge.
Restrict that curve to an initial segment and slow its clock
to the unit interval. The resulting auxiliary interpolation is
onto because every old curve remains, unchanged.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {X Y E A U : Type*}

variable [MetricSpace Y] {G : SimpleGraph X} {F : Interpolation G Y} {p : A → Y}

structure Attachment (F : Interpolation G Y) (z : Y) where
  owner : X
  path : ℝ → Y
  speed : LipschitzWith 1 path
  start : path 0 = F.send owner
  finish : path 1 = z

namespace Attachment

variable {z : Y} (W : Attachment F z)

def fixedAt (F : Interpolation G Y) (x : X) : Attachment F (F.send x) where
  owner := x
  path _ := F.send x
  speed := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro s t
    rw [dist_self]; positivity
  start := rfl
  finish := rfl

theorem exists_path (F : Interpolation G Y) (z : Y) : Nonempty (Attachment F z) := by
  obtain ⟨x,y,t,ht,rfl⟩ := F.covers z
  refine ⟨⟨x,fun s => F.curve x y (s*t),?_,by rw [zero_mul,F.start],by rw [one_mul]⟩⟩
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro u v
  refine (lipschitzWith_iff_dist_le_mul.mp (F.speed x y) _ _).trans ?_
  rw [Real.dist_eq,Real.dist_eq,← sub_mul,abs_mul,abs_of_nonneg ht.1]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) ht.2) (by positivity)

theorem close : dist (F.send W.owner) z ≤ 1 := by
  have hh := lipschitzWith_iff_dist_le_mul.mp W.speed 0 1
  rwa [W.start,W.finish,Real.dist_eq,zero_sub,abs_neg,abs_one,NNReal.coe_one,one_mul] at hh

theorem reverse : LipschitzWith 1 (fun s => W.path (1-s)) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro s t
  have hh := lipschitzWith_iff_dist_le_mul.mp W.speed (1-s) (1-t)
  rwa [Real.dist_eq,sub_sub_sub_cancel_left,abs_sub_comm,← Real.dist_eq] at hh

end Attachment

namespace Hair

variable (P : ∀ a, Attachment F (p a))

def owners (a : A) := (P a).owner

def curves : X ⊕ A → X ⊕ A → ℝ → Y
  | .inl x, .inl y => F.curve x y
  | .inl x, .inr a => if x = (P a).owner then (P a).path else fun _ => F.send x
  | .inr a, .inl _ => fun s => (P a).path (1-s)
  | .inr a, .inr _ => fun _ => p a

private theorem fixed (y : Y) : LipschitzWith 1 (fun _ : ℝ => y) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro u v
  rw [dist_self]; positivity

def install : Interpolation (graph G (owners P)) Y where
  send := Sum.elim F.send p
  curve := curves P
  speed := by
    rintro (x|a) (y|b)
    · exact F.speed x y
    · simp only [curves]
      split
      · exact (P b).speed
      exact fixed _
    · exact (P a).reverse
    exact fixed _
  start := by
    rintro (x|a) (y|b)
    · exact F.start x y
    · simp only [curves,Sum.elim_inl]
      split
      · rename_i h
        rw [h,(P b).start]
      rfl
    · simpa only [curves,sub_zero,Sum.elim_inr] using (P a).finish
    rfl
  finish := by
    rintro (x|a) (y|b) h
    · exact F.finish _ _ h
    · change x = (P b).owner at h
      rw [curves,ite_eq_left h]
      exact (P b).finish
    · change y = (P a).owner at h
      simp only [curves,h,sub_self]
      exact (P a).start
    exact (show False from h).elim
  covers z := by
    obtain ⟨x,y,t,ht,he⟩ := F.covers z
    exact ⟨.inl x,.inl y,t,ht,he⟩

theorem nearby (x : X ⊕ A) :
    dist (F.send (back (owners P) x)) ((install P).send x) ≤ 1 := by
  rcases x with x|a
  · exact (show dist (F.send x) (F.send x) ≤ 1 by rw [dist_self]; exact zero_le_one)
  exact (P a).close

theorem five (hg : G.Connected) {D₀ : ℝ} (hD : 3 ≤ D₀)
    (h : ∀ x y, dist (F.send x) (F.send y) ≤ 10 → gd G x y ≤ D₀/10)
    (x y : X ⊕ A) (hxy : dist ((install P).send x) ((install P).send y) ≤ 5) :
    gd (graph G (owners P)) x y ≤ D₀ := by
  have hy := nearby P y
  rw [dist_comm] at hy
  have hu := (dist_triangle _ _ _).trans (add_le_add (nearby P x)
    ((dist_triangle _ _ _).trans (add_le_add hxy hy)))
  have ht := h _ _ (hu.trans (by norm_num : (1:ℝ)+(5+1) ≤ 10))
  exact (via G (owners P) hg x y).trans (by linarith)

end Hair
end KiwiLean.R412.Routing
