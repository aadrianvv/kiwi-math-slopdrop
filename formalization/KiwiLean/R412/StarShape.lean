import KiwiLean.R412.ScoreLengths
import KiwiLean.R412.InitialSeparator

/-!
# R412: the nominal chart and its extensions

The star is specified before the LP, by oriented base names, cuts
and endpoint zero-pairs at gates. Its actual edge costs are then
computed from the trial. A nonnegative extension at either end
is allowed, so the one-edge convention needs no special reader.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Perturbation

variable {X J I E : Type*} {B L : Type} [Fintype X] [Fintype J] [Fintype I] [Nonempty I]
  [Fintype E] [Fintype L] [DecidableEq L] (R : Scheme X J I B L E)

structure StarShape (c : B) (V F : Type) where
  cut : SplitTree V F
  name : F ↪ E
  reverse : F → Bool
  active : ∀ x, R.atlas.tag x = c → ∀ f, R.plan.incident x (name f)
  exits : ∀ l, R.atlas.graph.src l = c → ∀ g, name g ≠ R.plan.long l →
    ∃ e, name e = R.plan.long l ∧ 20*R.D < (R.ruler (name e)).ρ (R.ruler (name e)).right ∧
      (∀ f, f ≠ e → cut.inSide e false f) ∧
      (∀ f, let D := R.ruler (name f)
            D.sameSite (R.atlas.gate l)
              (if cut.side f (cut.u e) = reverse f then D.left else D.right))

namespace StarShape

variable {R} {V F : Type} {c : B} (S : R.StarShape c V F)

structure Margins where
  left : F → ℝ
  right : F → ℝ
  left_nn : ∀ f, 0 ≤ left f
  right_nn : ∀ f, 0 ≤ right f
  pinned : ∀ l, R.atlas.graph.src l = c → ∀ g, S.name g ≠ R.plan.long l →
    ∀ e, S.name e = R.plan.long l → ∀ f,
      (if S.cut.side f (S.cut.u e) then right f else left f) = 0

def bare : S.Margins where
  left _ := 0
  right _ := 0
  left_nn _ := le_rfl
  right_nn _ := le_rfl
  pinned _ _ _ _ _ _ _ := by simp

variable [DecidableEq X] (T : R.Trial) (H : R.LocalTests) (A : ℝ) (M : S.Margins)

def channel : ChannelMap E F where
  name := S.name
  reverse := S.reverse
  shift f := M.left f + if S.reverse f then A*T.length (S.name f) else 0

def extended (H : R.LocalTests) (ha : 0 ≤ A) : SplitTree V F :=
  { S.cut with
    cost f := M.left f + A*T.length (S.name f) + M.right f
    nn f := add_nonneg (add_nonneg (M.left_nn f)
      (mul_nonneg ha (T.score_bounds H _ (R.ruler (S.name f)).right).1)) (M.right_nn f) }

include H in
theorem initial_nonneg (ha : 0 ≤ A) (f : F) (x : X) :
    0 ≤ (T.reader (S.channel T A M) A).initial x f := by
  obtain ⟨hl,hu⟩ := T.score_bounds H (S.name f) x
  simp only [Trial.reader,ChannelMap.reader,ChannelMap.direction,channel]
  by_cases h : S.reverse f = true <;> simp only [h,Bool.false_eq_true,ite_false,ite_true] <;>
    linarith [M.left_nn f,mul_le_mul_of_nonneg_left hu ha,mul_nonneg ha hl]

end StarShape
end KiwiLean.R412.Routing.Scheme
