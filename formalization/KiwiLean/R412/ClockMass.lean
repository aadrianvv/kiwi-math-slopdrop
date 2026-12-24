import KiwiLean.R412.ClockBumpBound

/-!
# R412: the ball-mass estimate from (L2) and (L12)

The local LP constraint controls a ball at its last useful scale.
If there is no such scale, count all vertices against their actual
label budgets. The statement allows an arbitrary subsequent metric
enlargement.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump.Clock

variable {X I : Type*} [Fintype X] {M N m : ℕ} {C : Clock X I M N m}
  {W : History X M} {x : X} {U : Finset I} {z : I → X} {t : ℝ}

structure Volume (C : Clock X I M N m) (z : I → X) : Prop where
  anchor : ∀ i ∈ C.labels.labels, z i ∈ C.labels.points i
  start : (Fintype.card X : ℝ) ≤ C.s 0
  stop : C.s N = 1
  point : ∀ x, (∑ i ∈ C.labels.labels with z i = x, C.labels.mass i) ≤ C.K
  capped : ∀ j ≤ N, ∀ x y, C.base j x y ≤ 1
  local_mass : ∀ j ≤ N, ∀ x,
    ∑ i ∈ C.labels.labels, C.labels.mass i * (1-C.base j x (z i)) ≤ 10*C.K*C.s j

theorem Volume.total (V : C.Volume z) (H : C.Input) (hU : U ⊆ C.labels.labels) :
    ∑ i ∈ U, C.labels.mass i ≤ C.K*C.s 0 := by
  apply (sum_le_sum_of_subset_of_nonneg hU (fun i hi _ => C.labels.nonnegative _ hi)).trans
  rw [← sum_fiberwise C.labels.labels z C.labels.mass]
  have he := sum_le_card_nsmul univ
    (fun x => ∑ i ∈ C.labels.labels with z i = x, C.labels.mass i) C.K
    (fun x _ => V.point x)
  rw [card_univ,nsmul_eq_mul,mul_comm] at he
  exact he.trans (mul_le_mul_of_nonneg_left V.start H.hk.le)

variable [DecidableEq X]

theorem Volume.small (V : C.Volume z) (H : C.Input) (HW : C.Complete W) (hp : C.Passing W)
    (hU : U ⊆ C.labels.labels) {j : ℕ} (hj : j ≤ N)
    (hb : ∀ i ∈ U, pdist (C.delta W N) x (z i) < C.u j) :
    ∑ i ∈ U, C.labels.mass i ≤ 20*C.K*C.s j := by
  have hh : (∑ i ∈ U, C.labels.mass i) * (1/2) ≤ 10*C.K*C.s j := by
    rw [sum_mul]
    refine le_trans (sum_le_sum (g := fun i => C.labels.mass i * (1-C.base j x (z i))) ?_) ?_
    · intro i hi
      have he := global_small_ball H HW hp hj ((HW.dominated hj x _).trans_lt (hb i hi))
      exact mul_le_mul_of_nonneg_left (by linarith) (C.labels.nonnegative _ (hU hi))
    · exact (sum_le_sum_of_subset_of_nonneg hU (fun i hi _ =>
        mul_nonneg (C.labels.nonnegative _ hi) (sub_nonneg.mpr (V.capped j hj x _)))).trans
          (V.local_mass j hj x)
  linarith

theorem ball_mass (V : C.Volume z) (H : C.Input) (HW : C.Complete W) (hp : C.Passing W)
    (hU : U ⊆ C.labels.labels) (ht : 1 ≤ t)
    (hb : ∀ i ∈ U, pdist (C.delta W N) x (z i) ≤ t) :
    ∑ i ∈ U, C.labels.mass i ≤ 20 * scaleCost M C.b * C.K * t := by
  have hk := H.hk
  rcases H.last_ball ht V.stop with h0|⟨j,hj,hp',he⟩
  · have hh := (V.total H hU).trans (mul_le_mul_of_nonneg_left h0 hk.le)
    have hc := H.scale_pos
    have ht' := zero_lt_one.trans_le ht
    exact hh.trans (by nlinarith [mul_pos (mul_pos hc hk) ht'])
  · have hw := V.small H HW hp hU hj.le (fun i hi => (hb i hi).trans_lt hp')
    exact (hw.trans (mul_le_mul_of_nonneg_left he (by positivity))).trans (le_of_eq (by ring))

end KiwiLean.R412.Bump.Clock
