import KiwiLean.R412.ShapeGates

/-!
# R412: the extension scale and every simultaneous slot draw

The same bound works for every local reader. All directed
deterministic scores lie in their unprolonged ranges. The noise
is bounded by the diameter times the number of active dyadic
partition cells, using zero noise at one auxiliary point.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Perturbation

variable {X J I E : Type*} {B L : Type} [Fintype X] [Fintype J] [Fintype I] [Nonempty I]
  [Fintype E] [Fintype L] [DecidableEq L] (R : Scheme X J I B L E)

def lip : ℝ := ((levels (Fintype.card X)+4:ℕ):ℝ)*R.M
def maxNoise : ℝ := R.lip*Fintype.card X
abbrev amp := amplification R.b (levels (Fintype.card X)) R.M

variable {R} [DecidableEq X] (T : R.Trial) (H : R.LocalTests)

def Trial.cap := R.amp * peak univ T.length + R.maxNoise
def Trial.longer := 100*R.b*(1+T.cap)

theorem Trial.amp_pos (W : Series T.D (levels (Fintype.card X)) R.M) : 0 < R.amp := by
  have hb : (0:ℝ) < R.b := T.O.pos
  have hm := W.pos
  unfold amp amplification
  positivity

namespace StarShape

variable {V F : Type} {c : B} (S : R.StarShape c V F)
  (M : S.Margins) (W : Series T.D (levels (Fintype.card X)) R.M)

abbrev fields := W.array (T.reader (S.channel T R.amp M) R.amp)

include H

theorem nominal (f : F) (x : X) :
    M.left f ≤ (S.fields T M W).initial x f ∧
    (S.fields T M W).initial x f ≤ M.left f + R.amp*T.length (S.name f) := by
  obtain ⟨hl,hu⟩ := T.score_bounds H (S.name f) x
  have ha := (T.amp_pos W).le
  simp only [fields,Series.array,Trial.reader,ChannelMap.reader,ChannelMap.direction,channel]
  by_cases h : S.reverse f = true <;> simp only [h,Bool.false_eq_true,ite_false,ite_true] <;>
    constructor <;> linarith [mul_le_mul_of_nonneg_left hu ha,mul_nonneg ha hl]

theorem margin (ha : ∃ u, R.aux u) (f : F) (x : X) (σ : Grid X E R.b) :
    M.left f - R.maxNoise ≤ (S.fields T M W).scores x σ f ∧
    (S.fields T M W).scores x σ f ≤ M.left f + R.amp*T.length (S.name f) + R.maxNoise := by
  obtain ⟨u,hu⟩ := ha
  have hp := (S.fields T M W).score_lipschitz (W.overlap _) x u σ f
  have hf : u ∈ (S.fields T M W).forbidden f := R.mem_forbidden.mpr (.inl hu)
  erw [(S.fields T M W).forbidden_zero hf σ,sub_self,sub_zero] at hp
  have hh := hp.trans (mul_le_mul_of_nonneg_left
    ((T.distance H x u).1.trans (T.distance H x u).2) (by positivity))
  change |(S.fields T M W).scores x σ f - (S.fields T M W).initial x f| ≤ R.maxNoise at hh
  obtain ⟨hl,hr⟩ := S.nominal T H M W f x
  constructor <;> linarith [abs_le.mp hh]

theorem score_bound (ha : ∃ u, R.aux u) (f : F) (x : X) (σ : Grid X E R.b) :
    |(S.fields T M W).scores x σ f| ≤ M.left f + T.cap := by
  obtain ⟨hl,hr⟩ := S.margin T H M W ha f x σ
  have hp := mul_le_mul_of_nonneg_left (le_peak T.length (mem_univ (S.name f))) (T.amp_pos W).le
  have hq : 0 ≤ R.amp*T.length (S.name f) := mul_nonneg (T.amp_pos W).le
    (T.score_bounds H _ (R.ruler (S.name f)).right).1
  unfold Trial.cap
  apply abs_le.mpr
  constructor <;> linarith [M.left_nn f]

end StarShape
end KiwiLean.R412.Routing.Scheme
