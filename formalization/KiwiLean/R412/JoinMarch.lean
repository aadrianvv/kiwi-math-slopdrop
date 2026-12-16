import KiwiLean.R412.MetricMarch

/-!
# R412: concatenating disjoint passage sets

The second coordinate clock is translated, not rescaled. At a
zero-duration initial segment the simultaneous endpoint belongs
to the second clock, so the cover survives even at t = 0.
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

namespace March

variable {T : Host Y E} {x y z : Y} {a b : ℝ} (P : March T x y a) (Q : March T y z b)

def switchAt (t : ℝ) := if t ≤ a then P.run t else Q.run (t-a)

theorem switch_left {t : ℝ} (ht : t ≤ a) : P.switchAt Q t = P.run t :=
  ite_eq_left ht

theorem switch_right {t : ℝ} (ht : a ≤ t) : P.switchAt Q t = Q.run (t-a) := by
  rcases ht.eq_or_lt with rfl|h
  · rw [P.switch_left Q le_rfl,P.finish,sub_self,Q.start]
  exact ite_eq_right (not_le.mpr h)

theorem switch_lip (s : ℝ) (hs : s ∈ Set.Icc 0 (a+b))
    (t : ℝ) (ht : t ∈ Set.Icc 0 (a+b)) :
    dist (P.switchAt Q s) (P.switchAt Q t) ≤ |s-t| := by
  have right (u : ℝ) (hu : u ≤ a+b) (ha : a ≤ u) : u-a ∈ Set.Icc 0 b :=
    ⟨sub_nonneg.mpr ha,by linarith⟩
  have split {u v : ℝ} (hu : u ∈ Set.Icc 0 a) (hv : v-a ∈ Set.Icc 0 b) :
      dist (P.run u) (Q.run (v-a)) ≤ |u-v| := by
    have hl := P.lip u hu a ⟨P.nn,le_rfl⟩
    have hr := Q.lip 0 ⟨le_rfl,Q.nn⟩ _ hv
    rw [P.finish,abs_of_nonpos (sub_nonpos.mpr hu.2)] at hl
    rw [Q.start,zero_sub,abs_neg,abs_of_nonneg hv.1] at hr
    linarith [dist_triangle (P.run u) y (Q.run (v-a)),neg_le_abs (u-v)]
  rcases le_total s a with hs'|hs' <;> rcases le_total t a with ht'|ht'
  · rw [P.switch_left Q hs',P.switch_left Q ht']
    exact P.lip _ ⟨hs.1,hs'⟩ _ ⟨ht.1,ht'⟩
  · rw [P.switch_left Q hs',P.switch_right Q ht']
    exact split ⟨hs.1,hs'⟩ (right _ ht.2 ht')
  · rw [P.switch_right Q hs',P.switch_left Q ht',dist_comm,abs_sub_comm]
    exact split ⟨ht.1,ht'⟩ (right _ hs.2 hs')
  rw [P.switch_right Q hs',P.switch_right Q ht']
  simpa only [sub_sub_sub_cancel_right] using Q.lip _ (right _ hs.2 hs') _ (right _ ht.2 ht')

def affine (i : E × Bool) (t : ℝ) :=
  if i ∈ P.pieces then P.coord i t else Q.coord i (t-a)

def join (h : Disjoint P.pieces Q.pieces) : March T x z (a+b) where
  run := P.switchAt Q
  pieces := P.pieces ∪ Q.pieces
  coord := P.affine Q
  nn := add_nonneg P.nn Q.nn
  start := (P.switch_left Q P.nn).trans P.start
  finish := by rw [P.switch_right Q (le_add_of_nonneg_right Q.nn),add_sub_cancel_left,Q.finish]
  lip := P.switch_lip Q
  speed i s t := by
    by_cases hi : i ∈ P.pieces
    · simp only [affine,ite_eq_left hi,P.speed]
    simp only [affine,ite_eq_right hi,Q.speed,sub_sub_sub_cancel_right]
  cover h₀ t ht := by
    by_cases h₁ : t ≤ a ∧ 0 < a
    · obtain ⟨i,hi,hu,he⟩ := P.cover h₁.2 t ⟨ht.1,h₁.1⟩
      refine ⟨i,mem_union_left _ hi,?_⟩
      simp only [affine,ite_eq_left hi,P.switch_left Q h₁.1,hu,he,and_self]
    have ha : a ≤ t := le_of_not_gt fun h => h₁ ⟨h.le,ht.1.trans_lt h⟩
    have hb : 0 < b := by
      by_contra! h
      exact h₁ ⟨by linarith [ht.2],by linarith⟩
    obtain ⟨i,hi,hu,he⟩ := Q.cover hb (t-a) ⟨by linarith,by linarith [ht.2]⟩
    have hn : i ∉ P.pieces := fun hu => disjoint_left.mp h hu hi
    refine ⟨i,mem_union_right _ hi,?_⟩
    simp only [affine,ite_eq_right hn,P.switch_right Q ha,hu,he,and_self]

theorem join_onto (h : Disjoint P.pieces Q.pieces) {e : E} (hp : P.Onto e) :
    (P.join Q h).Onto e := by
  intro t ht
  obtain ⟨u,hu,he⟩ := hp t ht
  exact ⟨u,⟨hu.1,hu.2.trans (le_add_of_nonneg_right Q.nn)⟩,(P.switch_left Q hu.2).trans he⟩

end March
end KiwiLean.R412.Routing
