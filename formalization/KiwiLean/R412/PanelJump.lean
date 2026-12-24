import KiwiLean.R412.PanelChoice
import KiwiLean.R412.LabelScore
import KiwiLean.R412.SchemeWindows

/-!
# R412: the lifted chart estimates before reconstruction

For two labels using one star, compare each actual perturbed score
in that star. On opposite tags the same statements apply to the
single shared base channel, with the appropriate sign. Retain the
cost per coordinate for use in both interval and tree travel.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Perturbation Markers

variable {X J I E : Type*} {B L : Type} [Fintype L] [Fintype X] [Fintype E]
  [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}
  (T : R.Trial) (H : R.LocalTests)
  (W : Series T.D (levels (Fintype.card X)) R.M)
  (σ : Grid X E R.b) {F : Type} (P : ChannelMap E F)
  {x y : X}

namespace Trial

def sample := (W.array (T.reader P R.amp)).scores (m := gridSize (Fintype.card X))

theorem sample_difference (f : F) (x y : X) :
    |T.sample W P x σ f - T.sample W P y σ f| ≤
      R.amp*|T.Bscore (P.name f) x - T.Bscore (P.name f) y| + R.lip*pdist T.D x y := by
  let C := W.array (T.reader P R.amp)
  have he := C.score_lipschitz (W.overlap _) x y σ f
  have hh : |C.initial x f-C.initial y f| = R.amp*|T.Bscore (P.name f) x-T.Bscore (P.name f) y| :=
    P.jump T.Bscore R.forbidden R.amp (T.amp_pos W).le f x y
  rw [← hh]
  change |C.scores x σ f-C.scores y σ f| ≤ _ + _ * pdist C.D x y
  rw [show C.scores x σ f-C.scores y σ f = (C.initial x f-C.initial y f) +
      (C.scores x σ f-C.initial x f-(C.scores y σ f-C.initial y f)) by ring]
  exact (abs_add_le ..).trans (add_le_add le_rfl he)

include H in
theorem sample_step {f : F} (h : R.graph.Adj x y)
    (hu : x ∈ R.support (P.name f) ∧ y ∈ R.support (P.name f)) :
    |T.sample W P x σ f - T.sample W P y σ f| ≤ R.amp*(2*R.T₀)+R.lip := by
  apply (T.sample_difference W σ P f x y).trans
  apply add_le_add (mul_le_mul_of_nonneg_left (T.score_step H h hu.1 hu.2) (T.amp_pos W).le)
  exact mul_le_of_le_one_right (by unfold lip; positivity)
    ((T.distance H x y).1.trans_eq (gd_adj h))

theorem sample_clean {f : F} {i : J×I×X}
    (hi : i ∈ R.sheet.labels.labels) (h : ¬(T.profileChart H).wraps T.C i)
    (hx : x ∈ R.sheet.labels.points i) (hy : y ∈ R.sheet.labels.points i)
    (he : x ∈ R.support (P.name f) ∧ y ∈ R.support (P.name f)) :
    |T.sample W P x σ f - T.sample W P y σ f| ≤
      (2*R.amp*R.T₀*R.loss + R.lip)*size T.D (R.sheet.labels.points i) := by
  apply (T.sample_difference W σ P f x y).trans
  refine (add_le_add (mul_le_mul_of_nonneg_left (T.clean_score H hi h hx hy he) (T.amp_pos W).le)
    (mul_le_mul_of_nonneg_left (le_size T.D hx hy) (show 0 ≤ R.lip by unfold lip; positivity))).trans_eq ?_
  ring

end Trial
end KiwiLean.R412.Routing.Scheme
