import KiwiLean.R412.CommonAxis
import KiwiLean.R412.ChartLocality

/-!
# R412: the actual oriented gap on a common edge, (9) after clipping

The clipping cases use one endpoint comparison. In the remaining
case combine the two local outward prices and the common channel's
single noise difference. This includes coinciding tags, opposite
tags, zero prices and one-edge charts in the same argument.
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

variable {e : E}
include A U

theorem displayed_gap (hx : R.plan.incident x e) (hy : R.plan.incident y e)
    (hg : 10000*R.D ≤ (R.ruler e).ρ y - (R.ruler e).ρ x) :
    (R.amp/2)*(T.Bscore e y-T.Bscore e x) ≤ D.display e y - D.display e x := by
  obtain ⟨l,k,he,hf,hl,hk,hs⟩ := A.share_long H hx hy hg
  have ht : R.atlas.graph.src l = R.atlas.tag y ∨ R.atlas.graph.dst l = R.atlas.tag y := by
    rcases hs with rfl|rfl
    · exact .inl hk
    exact .inr ((R.atlas.src_rev _).symm.trans hk)
  have ht' : R.atlas.graph.src k = R.atlas.tag x ∨ R.atlas.graph.dst k = R.atlas.tag x := by
    rcases hs with rfl|rfl
    · exact .inl hl
    exact .inr ((R.atlas.dst_rev _).trans hl)
  have hu := A.oriented D U hl false (y := y) (A.shield H hl ht false (by
    rw [← he] at hg; exact hg))
  have hv := A.oriented D U hk true (y := x) (A.shield H hk ht' true (by
    rw [← hf] at hg; simp only [along,ite_true]; linarith))
  simp only [he,along,Bool.false_eq_true,ite_false] at hu
  simp only [hf,along,ite_true,sub_sub_cancel,pdist_sym T.D y x] at hv
  obtain ⟨h₁,h₂⟩ := hu
  obtain ⟨h₃,h₄⟩ := hv
  by_cases hu : 0 < D.display e x
  · by_cases hv : 0 < R.amp*T.length e-D.display e y
    · have hcharge := A.shared_charge H T hl hk hs (by rw [he]; exact hg)
      rw [he] at hcharge
      exact absorb_prices T.O.one (by unfold lip; positivity) T.amp_budget
        (pdist_nn T.D x y) (T.price_nn l x) (T.price_nn k y) hcharge
        (T.pair_noise W σ x y e) (h₂ hu) (by linarith [h₄ hv])
    linarith [mul_le_mul_of_nonneg_left (T.score_bounds H e y).2 (T.amp_pos W).le]
  linarith [mul_nonneg (T.amp_pos W).le (T.score_bounds H e x).1]

theorem large_jump (hx : R.plan.incident x e) (hy : R.plan.incident y e)
    (hg : Coarse.allowance R.b R.D ≤ (R.ruler e).ρ y - (R.ruler e).ρ x) :
    100*R.U < D.display e y - D.display e x := by
  have hb : (1:ℝ) ≤ R.b := T.O.one
  have hd := (R.ruler e).hd
  have hi : 10000*(R.b:ℝ)^2 ≤ ((R.ruler e).ρ y-(R.ruler e).ρ x)/R.D :=
    (le_div_iff₀ hd).mpr hg
  have hh : 10000*(R.D:ℝ) ≤ (R.ruler e).ρ y-(R.ruler e).ρ x :=
    (le_div_iff₀ hd).mp (le_trans (by nlinarith) hi)
  have ht := T.score_rise H (x := x) (z := y) (e := e) (by linarith)
  have hc : 2000*(R.b:ℝ)^2 < ((R.ruler e).ρ y-(R.ruler e).ρ x)/R.D-20 := by nlinarith
  have hp := mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left hc (zero_lt_one.trans_le H.T_large.1)) (half_pos (T.amp_pos W))
  refine lt_of_lt_of_le ?_ (A.displayed_gap D U hx hy hh)
  unfold Scheme.U
  linarith [mul_le_mul_of_nonneg_left ht (half_pos (T.amp_pos W)).le]

theorem common_local (hx : R.plan.incident x e) (hy : R.plan.incident y e)
    (hj : |D.display e x - D.display e y| ≤ 100*R.U) :
    |(R.ruler e).ρ x - (R.ruler e).ρ y| ≤ Coarse.allowance R.b R.D := by
  apply le_of_not_gt
  intro h
  rcases lt_abs.mp h with h|h
  · exact (hj.not_gt ((A.large_jump D U hy hx h.le).trans_le (le_abs_self _)))
  rw [neg_sub] at h
  rw [abs_sub_comm] at hj
  exact hj.not_gt ((A.large_jump D U hx hy h.le).trans_le (le_abs_self _))

end Catalogue.Axes
end KiwiLean.R412.Routing.Scheme
