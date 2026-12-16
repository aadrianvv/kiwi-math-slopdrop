import KiwiLean.R412.StarShape

/-!
# R412: the gate test from static star geometry

Use only the declared zero-pairs, the orientation of each cut,
the lengths of long edges in the coarse rulers, and the absence
of a prolongation at a gate. In particular these tests do not
depend on the LP result, profiles, or perturbation draws.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme.StarShape
open Adaptive Perturbation

variable {X J I E : Type*} {B L : Type} [Fintype X] [Fintype J] [Fintype I] [Nonempty I]
  [Fintype E] [Fintype L] [DecidableEq L] {R : Scheme X J I B L E}
  {V F : Type} {c : B} (S : R.StarShape c V F)
  [DecidableEq X] (T : R.Trial) (H : R.LocalTests) (A : ℝ) (M : S.Margins)

private theorem side_zero {a d : Bool} {u v t j : ℝ} (h : (if a then v else u) = 0)
    (hj : j = if a = d then 0 else t) :
    (if a then u + A*t + v - ((u + if d then A*t else 0) +
      (if d then -1 else 1)*(A*j))
      else ((u + if d then A*t else 0) + (if d then -1 else 1)*(A*j))) = 0 := by
  cases a <;> cases d <;> simp_all

theorem vertex (ha : 0 ≤ A) (e f : F) (z : X)
    (hm : (if S.cut.side f (S.cut.u e) then M.right f else M.left f) = 0)
    (hs : let D := R.ruler (S.name f)
          D.sameSite z (if S.cut.side f (S.cut.u e) = S.reverse f then D.left else D.right)) :
    (S.extended T A M H ha).directed (((S.channel T A M).reader T.Bscore R.forbidden A).initial z)
      (S.cut.u e) f = 0 := by
  have hh := T.score_site H hs
  have hu : T.Bscore (S.name f) z =
      if S.cut.side f (S.cut.u e) = S.reverse f then 0 else T.length (S.name f) := by
    rw [hh]
    split
    · exact T.origin _
    · rfl
  exact side_zero A hm hu

theorem gates (ha : 0 < A) : T.Gates (S.channel T A M) (S.extended T A M H ha.le) c A := by
  refine ⟨S.active,fun l hl g hg => ?_⟩
  obtain ⟨e,he,hL,hleaf,hgate⟩ := S.exits l hl g hg
  refine ⟨e,he,?_,hleaf,fun f => S.vertex T H A M ha.le e f _
    (M.pinned l hl g hg e he f) (hgate f),S.initial_nonneg T H A M ha.le e⟩
  exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (M.left_nn e)
    (mul_pos ha (T.length_pos H hL))) (M.right_nn e)

end KiwiLean.R412.Routing.Scheme.StarShape
