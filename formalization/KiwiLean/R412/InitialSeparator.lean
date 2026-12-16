import KiwiLean.R412.GatePrefix
import KiwiLean.R412.GateCoordinates

/-!
# R412: the separator supplied by the initial star

Only deterministic endpoint tests are needed for the star reader.
A long link leaving this star ends in a leaf of the truncated tree.
In particular the far-side condition is empty. The proof does not
identify noises on two different occurrences along a long walk.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme.Trial
open Adaptive Perturbation

variable {X J I E : Type*} {B L : Type} [Fintype X] [Fintype J] [Fintype I] [Nonempty I]
  [Fintype E] [Fintype L] [DecidableEq L] {R : Scheme X J I B L E}
  [DecidableEq X] (T : R.Trial) {V F : Type}
  (P : ChannelMap E F) (Q : SplitTree V F) (c : B) (A : ℝ)

abbrev reader := P.reader T.Bscore R.forbidden A

structure Gates : Prop where
  active : ∀ x, R.atlas.tag x = c → ∀ f, R.plan.incident x (P.name f)
  endTest : ∀ l, R.atlas.graph.src l = c → ∀ g, P.name g ≠ R.plan.long l →
    ∃ e, P.name e = R.plan.long l ∧
      P.AtGate Q T.Bscore R.forbidden A e (R.atlas.gate l)

variable (H : R.LocalTests) (U : R.Pins)
  {P Q c A} (Z : T.Gates P Q c A)
  {n M : ℕ} (W : Series T.D n M)
  {l : L} {x y : X} {g : F}

include H U Z

theorem initial_separator (hA : 0 ≤ A) (hx : R.atlas.tag x = c)
    (hl : R.atlas.graph.src l = R.atlas.tag x) (hg : P.name g ≠ R.plan.long l)
    (h : R.plan.NearGate T.Bscore x l (2*R.b*R.T₀*pdist T.D x y)) :
    ∃ e d, (W.array (T.reader P A)).Separator Q g e false x y (R.atlas.gate l)
      R.b A R.T₀ d := by
  obtain ⟨e,he,hp⟩ := Z.endTest l (hl.trans hx) g hg
  refine ⟨e,|T.Bscore (P.name e) x - T.Bscore (P.name e) (R.atlas.gate l)|,hp.positive,
    hp.leaf _ (fun h => hg ((congrArg P.name h).trans he)),?_,hp.value hA x,
    .inr (fun f hf => (hp.no_far _ hf).elim),?_⟩
  · intro f hf
    have hn : P.name f ≠ R.plan.long l := by
      intro hh
      obtain rfl := P.name.injective (hh.trans he.symm)
      have := hf.2
      rw [Q.finish] at this
      contradiction
    have hu := mul_le_mul_of_nonneg_left (h _ (Z.active x hx f) hn) hA
    rw [← hp.rise hA f x] at hu
    exact (le_abs_self _).trans (hu.trans_eq (by ring_nf; rfl))
  · rw [he]
    exact T.near_gate H U hl h

end KiwiLean.R412.Routing.Scheme.Trial
