import KiwiLean.R412.OrientedTrip
import KiwiLean.R412.ClippedGap

/-!
# R412: the exact projection of an auxiliary junction

At a nominal junction all directed scores away from the junction
are zero. Behind the tested edge the competing maximum may be
positive, but the one on the opposite side vanishes. Hence even
at ties every projection is the correct nominal endpoint.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.SplitTree

variable {V K : Type*} {F : Type} (Q : SplitTree V F) {v : V} {s : F → ℝ}
  {e : F} {b : Bool}

theorem side_of_other {f : F} (h : Q.inSide e b f) (hn : Q.side e v ≠ b) :
    Q.side f (Q.endAt e b) = Q.side f v := by
  have he : f ≠ e := by
    rintro rfl
    have hu := h.1
    have hv := h.2
    rw [Q.start] at hu
    rw [Q.finish] at hv
    have := hu.trans hv.symm
    contradiction
  rw [Q.side_other_end he b (Q.side e v)]
  by_contra hf
  exact hn ((Q.inSide_of_ne (e := e) (b := Q.side e v) rfl hf).1.symm.trans h.1)

theorem vertex_suppressed (h : ∀ f, Q.directed s v f = 0) (hn : Q.side e v ≠ b) :
    Q.suppressed e b s := by
  intro f hf
  unfold directed
  rw [Q.side_of_other hf hn]
  exact h f

theorem vertex_nonneg (h : ∀ f, Q.directed s v f = 0) (u : V) (f : F) :
    0 ≤ Q.directed s u f := by
  have hh := h f
  unfold directed at hh ⊢
  cases Q.side f u <;> cases hv : Q.side f v <;>
    simp only [hv,Bool.false_eq_true,ite_true,ite_false] at hh ⊢ <;> linarith [Q.nn f]

variable [Fintype F] {leaf : K → V} {o : V} {t a : ℝ} {p : V → ℝ}

theorem vertex_max (h : ∀ f, Q.directed s v f = 0)
    (hm : Q.sideMax leaf s e b (Q.endAt e b) a) : 0 ≤ a := by
  obtain ⟨i,_,hi⟩ := hm.1
  rw [← hi]
  refine sum_nonneg fun f _ => ?_
  split
  · exact le_rfl
  · exact Q.vertex_nonneg h _ f

theorem vertex_projection [Fintype K] (ho : ∀ g, Q.side g o = false) (hl : Q.spans leaf)
    (h : ∀ f, Q.directed s v f = 0) (hp : Q.point o leaf s p) (e : F) :
    Q.project e p = Q.tip e v := by
  obtain ⟨w,hw⟩ := Q.raw_exists hl s e
  rw [Q.project_raw ho hp hw]
  obtain ⟨X,Y,hX,hY,rfl⟩ := hw
  have hh := h e
  unfold directed at hh
  unfold tip clip
  cases hv : Q.side e v <;> simp only [hv,Bool.false_eq_true,ite_true,ite_false] at hh ⊢
  · have hy := Q.side_zero (Q.vertex_suppressed h (e := e) (b := true) (by rw [hv]; decide)) hY
    exact max_eq_left (min_le_of_right_le (by linarith [Q.vertex_max h (b := false) hX]))
  have hx := Q.side_zero (Q.vertex_suppressed h (e := e) (b := false) (by rw [hv]; decide)) hX
  rw [min_eq_left (by linarith [Q.vertex_max h (b := true) hY]),max_eq_right (Q.nn _)]

end KiwiLean.R412.SplitTree
