import KiwiLean.R412.GateSample
import KiwiLean.R412.ChoiceTrip

/-!
# R412: the same perturbed position in either orientation

Each local name is read once in the private grid. Undoing the
sign and affine shift therefore gives the exact common-channel
score, even when the local edge has a backward prolongation.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Perturbation

variable {X J I : Type*} {B L E : Type} [Fintype L] [Fintype X] [Fintype E]
  [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}
  (T : R.Trial) (H : R.LocalTests)
  (W : Series T.D (levels (Fintype.card X)) R.M) (σ : Grid X E R.b)
  {F : Type} (P : ChannelMap E F) {c : B}

theorem Trial.sample_affine (x : X) (f : F) :
    T.sample W P x σ f = P.shift f + P.direction f * T.baseScore W σ x (P.name f) := by
  change P.shift f + P.direction f * (R.amp * T.Bscore (P.name f) x) + P.direction f *
    (W.array (P.reader T.Bscore R.forbidden R.amp)).noise x σ f =
    P.shift f + P.direction f * (0 + 1 * (R.amp * T.Bscore (P.name f) x) + 1 *
      (W.array ((ChannelMap.identity E).reader T.Bscore R.forbidden R.amp)).noise x σ (P.name f))
  rw [ChannelMap.same_noise W P T.Bscore R.forbidden R.amp x σ f]
  ring

theorem Trial.reverse_sample (x : X) (f : F) :
    P.toBase f (T.sample W P x σ f) = T.baseScore W σ x (P.name f) := by
  rw [T.sample_affine,ChannelMap.toBase,add_sub_cancel_left]
  unfold ChannelMap.direction
  split <;> ring

theorem Panel.open_value (S : R.Panel c) (x : X) (f : S.F)
    (hi : T.baseScore W σ x (S.S.name f) ∈ Set.Ioo 0 (R.amp*T.length (S.S.name f))) :
    S.values T H W σ x f ∈ Set.Ioo 0 ((S.tree T H).cost f) := by
  let M := S.margins T H
  change T.sample W (S.oriented T H) x σ f ∈
    Set.Ioo 0 (M.left f + R.amp*T.length (S.S.name f) + M.right f)
  rw [T.sample_affine]
  change M.left f + (if S.S.reverse f then R.amp*T.length (S.S.name f) else 0) +
    (if S.S.reverse f then -1 else 1)*T.baseScore W σ x (S.S.name f) ∈ _
  cases hf : S.S.reverse f <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;>
    constructor <;> linarith [hi.1,hi.2,M.left_nn f,M.right_nn f]

end KiwiLean.R412.Routing.Scheme
