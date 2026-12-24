import KiwiLean.R412.TrialQuiet

/-!
# R412: the two possible auxiliary witnesses

One hop to the far gate is already cheap, or (8) on the initial
star bounds the distance to the near gate by the maximum of the
travel bound and just one missing deterministic score.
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
  [DecidableEq X] (T : R.Trial) (H : R.LocalTests) (U : R.Pins)
  {l : L} {x y : X} {r : ℝ}

include H U

theorem near_gate (hl : R.atlas.graph.src l = R.atlas.tag x)
    (h : R.plan.NearGate T.Bscore x l r) :
    pdist T.D x (R.atlas.gate l) ≤
      max r |T.Bscore (R.plan.long l) x-T.Bscore (R.plan.long l) (R.atlas.gate l)| := by
  have hp : R.atlas.tag x = R.atlas.tag (R.atlas.gate l) :=
    hl.symm.trans (R.atlas.gate_tag l).symm
  apply T.aux_bound H (local_choice (o := none) hp) (U.gate l)
    (le_max_of_le_right (abs_nonneg _))
  intro t ht
  obtain ⟨he,hx,hy⟩ := R.plan.mem_block.mp ht
  rw [hx,hy,T.projected_score H,T.projected_score H]
  by_cases hh : t.1 = R.plan.long l
  · rw [hh]
    exact le_max_right ..
  exact le_max_of_le_left (h t.1 he hh)

theorem far_gate (hl : R.atlas.graph.src l = R.atlas.tag x)
    (h : R.plan.Quiet T.Bscore x (R.atlas.head l) (.single l)
      (2*R.b*R.T₀*pdist T.D x y)) :
    pdist T.D x (R.atlas.head l) ≤ separationFactor R.b R.T₀*pdist T.D x y := by
  have hp : R.atlas.path x (R.atlas.head l) (.single l) :=
    ⟨hl,(R.atlas.head_tag l).symm⟩
  have hb := T.O.one
  have hd := pdist_nn T.D x y
  have hu := H.T_large.1
  have ht := zero_le_one.trans hu
  apply (T.aux_bound H (local_choice (o := some l) hp) (U.gate (R.atlas.rev l))
    (by positivity) h).trans
  apply mul_le_mul_of_nonneg_right _ hd
  unfold separationFactor
  have ha : (R.b:ℝ) ≤ (R.b:ℝ)^2 := by nlinarith
  linarith [sq_nonneg (R.b:ℝ),mul_le_mul_of_nonneg_right ha ht,
    mul_nonneg (sq_nonneg (R.b:ℝ)) ht]

end KiwiLean.R412.Routing.Scheme.Trial
