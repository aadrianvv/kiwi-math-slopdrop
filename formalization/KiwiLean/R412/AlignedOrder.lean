import KiwiLean.R412.AlignedScores

/-!
# R412: the ordered edge inequality

The LP orders every selected signed profile. Retention preserves
this order. A nonnegative total increase bounds every contributing
net peak, and the radial term has the same sign. The large-gap
lower estimate retains the explicit 20-unit loss at both ends.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive.Sheet.Aligned
open Threshold Bump Bump.Parameters

variable {X I B L E : Type*} [Fintype L] [DecidableEq L] [Fintype X]
  {N M m : ℕ} {aux : X → Prop} {b : ℝ} {S : Sheet X I B L E N}
  {J : S.Columns ↪ Fin m} {y : Point m} {C : Clock X I M N m}
  (O : S.Aligned J aux b y C) {e : E} {x z : X} {T : ℝ}

theorem beta_le (h : (S.ruler e).before x z) (j : Fin (N+1)) (a : Bool)
    (i : (O.lane j e a).J) :
    (O.net e j a).beta i x ≤ (O.net e j a).beta i z := by
  let R := S.labels.onSupport (S.support e)
  exact (R.marking (S.ruler e).left ((O.chain j e).raw.value i.val)).beta_mono
    (O.hs j).le (O.step a) S.K (((O.valid.directions j e).scalar i.val).mono x z h)

theorem pair_incr (h : (S.ruler e).before x z) (j : Fin (N+1)) :
    pdist (O.metric j e) x z ≤ O.pairScore e j z-O.pairScore e j x := by
  let V := O.net e j
  have ha (a : Bool) := (V a).total_mono (O.beta_le h j a)
  have he (a : Bool) := (V a).peak_le_total (O.beta_le h j a)
  change max ((V false).peak x z) ((V true).peak x z) ≤
    (V false).total z + (V true).total z - ((V false).total x + (V true).total x)
  exact max_le ((he false).trans (by linarith [ha true]))
    ((he true).trans (by linarith [ha false]))

theorem pulse_incr (h : (S.ruler e).before x z) (j : Fin (N+1)) :
    pdist (O.metric j e) x z ≤ O.pulse e z-O.pulse e x := by
  rw [pulse,pulse,← sum_sub_distrib]
  exact (O.pair_incr h j).trans (single_le_sum
    (fun i _ => (pdist_nn ..).trans (O.pair_incr h i)) (mem_univ j))

theorem pulse_le (h : (S.ruler e).before x z) : O.pulse e x ≤ O.pulse e z :=
  sub_nonneg.mp ((pdist_nn ..).trans (O.pulse_incr h 0))

omit [Fintype L] [DecidableEq L] [Fintype X] in
theorem radial_le (h : (S.ruler e).before x z) : S.radial e x ≤ S.radial e z := by
  apply Coarse.radial_mono (S.ruler e).hd
  rcases h with rfl|rfl|h
  · rw [(S.ruler e).origin]
    exact ((S.ruler e).bounds z).1
  · exact ((S.ruler e).bounds x).2
  · linarith [(S.ruler e).hd]

theorem score_incr (ht : 1 ≤ T) (h : (S.ruler e).before x z) (a) :
    pdist (O.vector a e) x z ≤ O.score e T z-O.score e T x := by
  have hu := radial_le h
  have hv := O.pulse_le h
  have hh := le_mul_of_one_le_left (sub_nonneg.mpr hu) ht
  unfold score
  cases a with
  | none =>
    change |S.radial e x-S.radial e z| ≤ _
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hu)]
    linarith
  | some j =>
    exact (O.pulse_incr h j).trans (by linarith)

theorem score_steep (ht : 0 ≤ T)
    (h : (S.ruler e).ρ x+10*S.D < (S.ruler e).ρ z) :
    T*(((S.ruler e).ρ z-(S.ruler e).ρ x)/S.D-20) ≤ O.score e T z-O.score e T x :=
  Coarse.score_rise (S.ruler e).hd ht ((S.ruler e).bounds x).1
    (by linarith [(S.ruler e).hd]) ((S.ruler e).bounds z).2
      (O.pulse_le (e := e) (x := x) (z := z) (.inr (.inr h)))

end KiwiLean.R412.Adaptive.Sheet.Aligned
