import KiwiLean.R412.ChargeScale

/-!
# R412: the bump part of (L13)

At small radii count only occupied carrier/profile cells and inner
partitions. At larger radii count the ancestors instead. Both cases
give an explicit degree-nineteen polynomial in M with b fixed.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump.Clock
open Parameters

variable {X I : Type*} {M N m h : ℕ} {C : Clock X I M N m}
  {W : History X M} {S : Finset X} {R t : ℝ} {U : Finset I} {x : X}

def bumpCost (M : ℕ) (b : ℝ) :=
  max ((M:ℝ)^5 * 600 * radix M / theta M b) ((M:ℝ)^2 * 4 * scaleCost M b)

theorem Input.bump_pos (H : C.Input) : 0 < bumpCost M C.b := by
  have hm := H.hm
  have hp := H.scale_pos
  exact lt_of_lt_of_le (by positivity) (le_max_right _ _)

theorem Input.short_cost (H : C.Input) (ht : 0 ≤ t) (hR : 0 < R) :
    (M^5 : ℕ) * (C.threshold * (6*t) / R) ≤ bumpCost M C.b * C.K * t / R := by
  have hk := H.hk
  have he := le_max_left ((M:ℝ)^5 * 600 * radix M / theta M C.b) ((M:ℝ)^2 * 4 * scaleCost M C.b)
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hk.le) ht) hR.le)
  unfold threshold
  push_cast
  ring

theorem Input.long_cost (H : C.Input) (hs : 0 ≤ t) (hR : 0 < R) (he : C.s h ≤ scaleCost M C.b*t) :
    (M*M:ℕ) * (4*C.K*C.s h/R) ≤ bumpCost M C.b * C.K * t / R := by
  have hk := H.hk
  have hh := le_max_right ((M:ℝ)^5 * 600 * radix M / theta M C.b) ((M:ℝ)^2 * 4 * scaleCost M C.b)
  refine le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he
      (show 0 ≤ 4*C.K by positivity)) hR.le) (Nat.cast_nonneg _)) ?_
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hk.le) hs) hR.le)
  push_cast
  ring

variable [Fintype X] [DecidableEq X]

theorem Input.small_window (H : C.Input) (HW : C.Complete W) (hh : h ≤ N)
    (hU : U ⊆ C.labels.labels) (hR : 0 < R) (ht : 0 ≤ t)
    (hb : ∀ y ∈ S, pdist (C.delta W N) x y ≤ 3*t) (hq : 3*t ≤ C.v h/(8*M))
    (he : ∀ i ∈ U, C.hit W h S R i) :
    ∑ i ∈ U, C.labels.mass i ≤ (M^5:ℕ) * (C.threshold * (6*t)/R) := by
  let : Nonempty X := ⟨W.tower.fallback⟩
  let : Nonempty (Fin M) := ⟨⟨0,H.hm⟩⟩
  unfold hit at he
  choose! k l r f hk using he
  let T := active (W.tower.color h) S ×ˢ active (W.colors h).outer S ×ˢ (univ : Finset (Fin M))
  have hc : T.card ≤ M^5 := by
    rw [show M^5 = (M*M)*(M*M*M) by ring]
    unfold T
    rw [card_product,card_product,card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul (H.active_carriers HW hh hb hq)
      (Nat.mul_le_mul_right M (HW.active_outer hh hb hq))
  have ht' := (H.scales hh).theta_pos
  have hd : 0 ≤ C.threshold := div_nonneg (mul_nonneg (by norm_num) H.radix_pos.le) ht'.le
  apply group_sum (a := k) (by positivity) hc (fun i hi => (hk i hi).active_key H hh hR)
  intro a _ V hv ha
  apply Patch.partition_density ht'.le (H.hs h hh) hd hR (by positivity : 0 ≤ 6*t)
    (hv.trans hU) (HW.patch_span hh hb a) (l := l) (r := r) (f := f)
    (fun i hi => (hk i (hv hi)).1) (fun i hi => (hk i (hv hi)).2.1)
  intro i hi
  rw [← ha i hi]
  exact (hk i (hv hi)).2.2

theorem bump_bound (H : C.Input) (HW : C.Complete W) (hh : h ≤ N)
    (hU : U ⊆ C.labels.labels) (hR : 0 < R) (ht : 0 ≤ t)
    (hb : ∀ y ∈ S, pdist (C.delta W N) x y ≤ 3*t)
    (he : ∀ i ∈ U, C.hit W h S R i) :
    ∑ i ∈ U, C.labels.mass i ≤ bumpCost M C.b * C.K * t / R := by
  rcases le_or_gt (3*t) (C.v h/(8*M)) with hq|hq
  · exact (H.small_window HW hh hU hR ht hb hq he).trans (H.short_cost ht hR)
  rcases H.last_carrier hh ht hq with h0|⟨j,hj,hp,hj'⟩
  · refine (H.base_charge hh hU hR he).trans ((le_mul_of_one_le_left ?_ ?_).trans (H.long_cost ht hR h0))
    · have hK := H.hk
      have hs := H.hs 0 (Nat.zero_le _)
      positivity
    · exact_mod_cast Nat.mul_pos H.hm H.hm
  · exact (H.ancestor_charge HW hh hj hU hR hb hp he).trans (H.long_cost ht hR hj')

end KiwiLean.R412.Bump.Clock
