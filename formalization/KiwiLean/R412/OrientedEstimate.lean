import KiwiLean.R412.EndEstimate

/-!
# R412: the crossing estimates in either base orientation

When the point is remote from its own gate both endpoint
comparisons apply to the actual (unclipped) shared score.
Otherwise one side is truncated in this panel; use the far-space
bound and charge its local price on the unclipped side.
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
  {C : R.Catalogue} (A : C.Axes)
  {T : R.Trial} {H : R.LocalTests} {W : Series T.D (levels (Fintype.card X)) R.M}
  {σ : Grid X E R.b} (D : C.Choice T H W σ) {l : L} {x y : X}

namespace Catalogue.Axes

variable (U : R.Pins)

def along (b : Bool) (t z : ℝ) := if b then t-z else z

theorem far_along (l : L) (T : R.Trial) (H : R.LocalTests) (x : X) :
    |T.Bscore (R.plan.long l) x - T.Bscore (R.plan.long l) (R.atlas.head l)| =
      T.length (R.plan.long l) - along (A.reverse l) (T.length (R.plan.long l))
        (T.Bscore (R.plan.long l) x) := by
  obtain ⟨hl,hu⟩ := T.score_bounds H (R.plan.long l) x
  rw [A.opposite,along]
  split
  · rw [T.origin,sub_zero,abs_of_nonneg hl,sub_sub_cancel]
  rw [abs_sub_comm]
  exact abs_of_nonneg (sub_nonneg.mpr hu)

theorem own_along (l : L) (T : R.Trial) (H : R.LocalTests) (x : X) :
    |T.Bscore (R.plan.long l) x - T.Bscore (R.plan.long l) (R.atlas.gate l)| =
      along (A.reverse l) (T.length (R.plan.long l)) (T.Bscore (R.plan.long l) x) := by
  obtain ⟨hl,hu⟩ := T.score_bounds H (R.plan.long l) x
  have he := A.ends l
  dsimp only at he
  rw [he,along]
  split
  · rw [abs_sub_comm]
    exact abs_of_nonneg (sub_nonneg.mpr hu)
  rw [T.origin,sub_zero,abs_of_nonneg hl]

include A U

theorem remote_display (hl : R.atlas.graph.src l = R.atlas.tag x) (hr : R.remote l x) :
    C.edge (D.pick x) = R.plan.long l ∧
    D.display (R.plan.long l) x = T.baseScore W σ x (R.plan.long l) ∧
    D.display (R.plan.long l) x ∈ Set.Ioo 0 (R.amp*T.length (R.plan.long l)) := by
  have hg := A.gate_ends l
  have hf := A.far x l hl
  obtain ⟨he,hp⟩ : C.edge (D.pick x) = R.plan.long l ∧
      D.pos x = T.baseScore W σ x (R.plan.long l) :=
    Panel.Realized.forced U (D.valid x) (D.tag x) hl hg hr hf
  have hh := D.display_self x
  rw [he,hp] at hh
  exact ⟨he,hh,hh.symm ▸ T.open_baseScore H U W σ hl hg hr hf⟩

theorem own_space (hl : R.atlas.graph.src l = R.atlas.tag x) (hr : R.remote l x) :
    (R.amp/2)*along (A.reverse l) (T.length (R.plan.long l)) (T.Bscore (R.plan.long l) x) ≤
      A.facing l T (D.display (R.plan.long l) x) := by
  let e := R.plan.long l
  have hn : |T.baseScore W σ x e - R.amp*T.Bscore e x| ≤
      (R.amp/2)*|T.Bscore e x - T.Bscore e (R.atlas.gate l)| := by
    have hu := (T.pinned_distances H U hl (U.tie l x hl hr)).1
    have hL : 0 ≤ R.lip := by unfold lip; positivity
    have hb : R.lip ≤ R.amp/2 := by
      linarith [T.amp_budget,mul_nonneg T.O.pos.le hL]
    exact (T.noise_budget W σ (U.gate l)).trans (mul_le_mul hb hu (pdist_nn ..)
      (half_pos (T.amp_pos W)).le)
  unfold e at hn
  rw [A.own_along l T H] at hn
  rw [(A.remote_display D U hl hr).2.1,facing]
  unfold along at hn ⊢
  cases hh : A.reverse l <;> simp only [hh,Bool.false_eq_true,ite_true,ite_false] at hn ⊢ <;>
    linarith [abs_le.mp hn]

theorem oriented (hl : R.atlas.graph.src l = R.atlas.tag x) (b : Bool)
    (hy : ¬R.remote l x → A.reverse l = b ∧
      ∀ f, R.plan.incident x f → f ≠ R.plan.long l → y ∈ R.forbidden f) :
    let e := R.plan.long l
    let t := T.length e
    let p := along b (R.amp*t) (D.display e x)
    let a := along b (R.amp*t) (T.baseScore W σ x e)
    (R.amp/2)*(t - along b t (T.Bscore e x)) ≤ R.amp*t - p ∧
    (0 < p → p ≤ a - R.amp*T.price l x + R.b*(R.lip*pdist T.D x y)) := by
  dsimp only
  constructor
  · by_cases hb : A.reverse l = b
    · subst b
      have hh := A.far_space D U hl
      rw [A.far_along l T H] at hh
      exact hh
    have hr : R.remote l x := Classical.byContradiction fun hn => hb (hy hn).1
    have hh := A.own_space D U hl hr
    unfold facing along at hh
    cases b <;> cases hv : A.reverse l <;>
      simp only [along,hv,Bool.false_eq_true,ite_true,ite_false] at hb hh ⊢ <;>
      first | contradiction | linarith
  by_cases hr : R.remote l x
  · rw [(A.remote_display D U hl hr).2.1,T.price_zero H U hl hr,mul_zero,sub_zero]
    exact fun _ => le_add_of_nonneg_right
      (mul_nonneg T.O.pos.le (mul_nonneg (by unfold lip; positivity) (pdist_nn ..)))
  obtain ⟨rfl,hh⟩ := hy hr
  exact A.outgoing_price D hl hh

end Catalogue.Axes
end KiwiLean.R412.Routing.Scheme
