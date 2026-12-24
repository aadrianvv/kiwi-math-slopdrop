import KiwiLean.R412.OrientedTrip
import KiwiLean.R412.StarContinuity

/-!
# R412: the minimizing star itinerary yields a temporary-graph trip

Exit e toward f, and enter f at its endpoint on the side of e.
The length on the intervening edges is exactly the cut distance.
This includes zero-length edges and ties at both entry points.
-/

set_option autoImplicit false
open scoped Classical
noncomputable section

namespace KiwiLean.R412.SplitTree
open Routing Perturbation

variable {X V E : Type*} {F : Type} [Fintype F] (Q : SplitTree V F)
  {P : ChannelMap E F} {Y : Temporary X E} {j : V → X}
  {e f : F} {t w : ℝ}

theorem exit_toward (hne : e ≠ f) (ht : 0 ≤ t) (ht' : t ≤ Q.cost e) (w : ℝ) :
    let u := Q.endAt e (Q.side e (Q.u f))
    Q.travel e f t w = |t - Q.tip e u| + Q.onEdge f w u := by
  have hh := Q.shift_other_edge hne.symm w
  simp only [travel,ite_eq_right hne,tip,Q.side_endAt]
  cases hs : Q.side e (Q.u f) <;>
    simp only [endAt,hs,Bool.false_eq_true,ite_true,ite_false] at hh ⊢
  · rw [sub_zero,abs_of_nonneg ht,min_eq_left (by linarith)]
  · rw [abs_of_nonpos (sub_nonpos.mpr ht'),min_eq_right (by linarith)]
    ring

theorem enter_from (u : V) (hw : 0 ≤ w) (hw' : w ≤ Q.cost f) :
    let v := Q.endAt f (Q.side f u)
    Q.onEdge f w u = pdist Q.metric u v + |Q.tip f v-w| := by
  simp only [onEdge,tip,Q.side_endAt]
  cases hs : Q.side f u <;> simp only [endAt,Bool.false_eq_true,ite_true,ite_false]
  · rw [zero_sub,abs_neg,abs_of_nonneg hw,pdist_sym,add_comm]
  · rw [abs_of_nonneg (sub_nonneg.mpr hw'),pdist_sym,add_comm]

variable {Q}

theorem JoinedAt.travel (H : Q.JoinedAt P Y j) {x y : X}
    (hx : Y.onEdge (P.name e) x) (hy : Y.onEdge (P.name f) y)
    (hp : Y.pos (P.name e) x = P.toBase e t) (hq : Y.pos (P.name f) y = P.toBase f w)
    (ht : 0 ≤ t) (ht' : t ≤ Q.cost e) (hw : 0 ≤ w) (hw' : w ≤ Q.cost f) :
    Y.Trip x y (Q.travel e f t w) := by
  by_cases hne : e = f
  · subst f
    have hh := Temporary.Trip.segment (P.name e) hx hy (.stay y)
    rwa [hp,hq,P.isometry,add_zero,← show Q.travel e e t w = |t-w| by simp [SplitTree.travel]] at hh
  let u := Q.endAt e (Q.side e (Q.u f))
  let v := Q.endAt f (Q.side f u)
  have he : Q.side e u = Q.side e v :=
    (Q.side_endAt _ _).trans (Q.side_other_end hne false _)
  have hf : Q.side f u = Q.side f v := (Q.side_endAt _ _).symm
  have hh := H.traverse hne (Q.touches_end _ _) (Q.touches_end _ _) hx hy he hf
  rw [hp,hq,loc,loc,P.isometry,P.isometry] at hh
  rw [Q.exit_toward hne ht ht' w,Q.enter_from u hw hw',← add_assoc]
  exact hh

end KiwiLean.R412.SplitTree
