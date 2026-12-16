import KiwiLean.R412.ForestScore

/-!
# R412: the nominal deterministic lengths

Both nets at each level vanish in the designated normalization
at the left endpoint. Thus the score lies between zero and the
right endpoint value, which is positive on every long edge.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme.Trial
open Adaptive Bump

variable {X J I E : Type*} {B L : Type} [Fintype X] [Fintype J] [Fintype I] [Nonempty I]
  [Fintype E] [Fintype L] [DecidableEq L] {R : Scheme X J I B L E}
  [DecidableEq X] (T : R.Trial) (H : R.LocalTests)

def length (e : E) := T.Bscore e (R.ruler e).right

theorem origin (e : E) : T.Bscore e (R.ruler e).left = 0 := by
  let x := (R.ruler e).left
  have hh (j : Fin (R.N+1)) (a : Bool) : (T.O.net e j a).total x = 0 := by
    change (T.O.net e j a).total (T.O.net e j a).left = 0
    simp [Net.total]
  have hu : R.sheet.radial e x = 0 := by
    apply Coarse.radial_flat
    change (R.ruler e).ρ (R.ruler e).left/(R.D:ℝ) ≤ 10
    rw [(R.ruler e).origin,zero_div]
    norm_num
  change R.T₀ * R.sheet.radial e x + T.O.pulse e x = 0
  simp only [hu,mul_zero,Sheet.Aligned.pulse,Sheet.Aligned.pairScore,hh,add_zero,sum_const_zero]

include H

theorem score_bounds (e : E) (x : X) : 0 ≤ T.Bscore e x ∧ T.Bscore e x ≤ T.length e := by
  have hp {u v : X} (h : (R.ruler e).before u v) : T.Bscore e u ≤ T.Bscore e v :=
    sub_nonneg.mp ((pdist_nn ..).trans (T.O.score_incr (e := e) H.T_large.1 h none))
  exact ⟨(T.origin e).symm.trans_le (hp (.inl rfl)),hp (.inr (.inl rfl))⟩

theorem length_pos {e : E} (h : 20*R.D < (R.ruler e).ρ (R.ruler e).right) :
    0 < T.length e := by
  have hd : (0:ℝ) < R.D := (R.ruler e).hd
  have h₀ := (R.ruler e).origin
  have hu := T.score_rise H (e := e) (x := (R.ruler e).left) (z := (R.ruler e).right)
    (by linarith)
  rw [h₀,sub_zero,T.origin,sub_zero] at hu
  exact lt_of_lt_of_le (mul_pos (zero_lt_one.trans_le H.T_large.1)
    (sub_pos.mpr ((lt_div_iff₀ hd).mpr h))) hu

theorem score_site {x u : X} {e : E} (h : (R.ruler e).sameSite x u) :
    T.Bscore e x = T.Bscore e u := by
  rcases h with rfl|h
  · rfl
  exact T.O.score_tied e H.flats (H.T_large.2 e) h

end KiwiLean.R412.Routing.Scheme.Trial
