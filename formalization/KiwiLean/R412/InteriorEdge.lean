import KiwiLean.R412.ClippedGap
import KiwiLean.R412.StarContinuity

/-!
# R412: the single-channel reconstruction in the open interval

Every point on a different edge projects to one of the endpoints.
Thus a raw score in the open interval, with both competing sides
suppressed, forces the exact assignment and its unclipped score.
-/

set_option autoImplicit false
open scoped Classical
noncomputable section

namespace KiwiLean.R412.SplitTree

variable {V F K : Type*} [Fintype F] (Q : SplitTree V F)
  {e f : F} {o : V} {leaf : K → V} {x : F → ℝ} {w : ℝ}

theorem project_other (h : f ≠ e) (w : ℝ) :
    Q.project e (Q.onEdge f w) = if Q.side e (Q.u f) then Q.cost e else 0 := by
  rw [project,Q.shift_other_edge h]
  split <;> ring

theorem on_edge_of_open (h : Q.project e (Q.onEdge f w) ∈ Set.Ioo 0 (Q.cost e)) :
    f = e := by
  by_contra he
  rw [Q.project_other he] at h
  split at h
  · exact h.2.false
  exact h.1.false

theorem open_exact [Fintype K] (ho : ∀ g, Q.side g o = false) (hl : Q.spans leaf)
    (hu : Q.suppressed e false x) (hv : Q.suppressed e true x)
    (hi : x e ∈ Set.Ioo 0 (Q.cost e)) (hp : Q.point o leaf x (Q.onEdge f w)) :
    f = e ∧ w = x e := by
  have hh := Q.project_raw ho hp (Q.raw_exact hl hu hv)
  rw [clip,min_eq_right hi.2.le,max_eq_right hi.1.le] at hh
  have he := Q.on_edge_of_open (e := e) (w := w) (f := f) (by rwa [hh])
  subst f
  rw [Q.project_onEdge] at hh
  exact ⟨rfl,hh⟩

end KiwiLean.R412.SplitTree
