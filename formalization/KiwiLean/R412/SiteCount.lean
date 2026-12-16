import KiwiLean.R412.TrackClasses

/-!
# R412: the number of anchor variables

A long list has distinct vertices already downstairs. A short
one has at most two sites, even when both endpoint vertices
project to the same point. Thus one never needs a bound on the
size or diameter of the covering graph.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Perturbation Markers

variable {X J I : Type*} {B L E : Type} [Fintype L] [Fintype X] [Fintype E]
  [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}

omit [Fintype L] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] in
theorem steps_le (R : Scheme X J I B L E) (e : E) :
    R.steps e+1 ≤ 2*Fintype.card X := by
  let A := R.ruler e
  have hn := Fintype.card_pos_iff.mpr (show Nonempty X from ⟨A.left⟩)
  rcases le_or_gt (R.steps e) 1 with h|h
  · omega
  have hu : Function.Injective A.site := by
    intro i j he
    by_contra hn
    have hh := A.site_separated h hn
    rw [he,sub_self,abs_zero] at hh
    linarith [A.hd]
  have hs := Fintype.card_le_of_injective A.site hu
  rw [Fintype.card_fin] at hs
  omega

omit [Fintype I] [Nonempty I] [DecidableEq L] in
theorem Tracks.Anchors.card {P : R.Tracks} (W : P.Anchors) :
    Fintype.card J ≤ Fintype.card E * (2*Fintype.card X) := by
  rw [Fintype.card_congr W.index]
  change Fintype.card (Σ e, Fin (R.steps e+1)) ≤ _
  rw [Fintype.card_sigma]
  refine (sum_le_sum (g := fun _ => 2*Fintype.card X) (fun e _ => ?_)).trans ?_
  · rw [Fintype.card_fin]
    exact steps_le R e
  simp

end KiwiLean.R412.Routing.Scheme
