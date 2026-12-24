import KiwiLean.R412.ProfileBudget

/-!
# R412: the complete first-crossing bound before enlargement

All prioritized bump charges, on both sides of the comparison
radius, and all profile charges are aggregated at each level.
This formulation uses an arbitrary real threshold and an arbitrary
specified region in a radius-3t ball, not a dyadic class.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump.Charts
open Clock

variable {X I E : Type*} [Fintype E] {M N m : ℕ} (Q : Charts X E)
  (C : Clock X I M N m)

def crossingCost := (N+1:ℝ) * (Q.profileCost C.b + bumpCost M C.b)
def initialCost := max (20 * scaleCost M C.b) (Q.crossingCost C)

variable {C}

theorem crossing_pos (H : C.Input) : 0 < Q.crossingCost C := by
  have hh := Q.profile_nn H.hb
  have he := H.bump_pos
  unfold crossingCost
  positivity

theorem initial_pos (H : C.Input) : 0 < Q.initialCost C :=
  (Q.crossing_pos H).trans_le (le_max_right ..)

variable {Q} [Fintype X] [DecidableEq X] {W : History X M} {D : PseudoMetricSpace X}
  {U : Finset I} {S : Finset X} {x : X} {r t : ℝ} {z : I → X}

theorem Coherent.crossing (L : Q.Coherent C W D) (V : Q.Valid C) (H : C.Input)
    (HW : C.Complete W) (h0 : ∀ a b, pdist (W.previous 0) a b = 0)
    (hr : 1 < r) (ht : r ≤ t) (hb : ∀ y ∈ S, pdist (C.delta W N) x y ≤ 3*t)
    (hu : U ⊆ C.labels.labels) (hs : ∀ i ∈ U, C.labels.points i ⊆ S)
    (hd : ∀ i ∈ U, r ≤ size (C.delta W N) (C.labels.points i)) :
    ∑ i ∈ U, C.labels.mass i ≤ Q.crossingCost C * C.K * t / r := by
  have hr' := zero_lt_one.trans hr
  have ht' := hr'.trans_le ht
  have hk := H.hk
  have ha := Q.profile_nn H.hb
  have hh := H.bump_pos
  have he (i : I) (hi : i ∈ U) :
      ∃ j : Fin (N+1), C.profile_hit j r i ∨ C.hit W j S r i := by
    obtain ⟨j,hj,h⟩ := HW.first_charge h0 (hs i hi) hr (hd i hi)
    exact ⟨⟨j,Nat.lt_succ_of_le hj⟩,h⟩
  let B := Q.profileCost C.b * C.K * t / r + bumpCost M C.b * C.K * t / r
  have hB : 0 ≤ B := by unfold B; positivity
  refine le_trans (assign hB he ?_) ?_
  · intro j Y hy hej
    have hj := Nat.le_of_lt_succ j.isLt
    exact alternatives hej
      (fun Z hz => L.profile_bound V H HW hj hr' ht hb ((hz.trans hy).trans hu)
        fun i hi => hs i (hy (hz hi)))
      (fun Z hz => bump_bound H HW hj ((hz.trans hy).trans hu) hr' ht'.le hb)
  · rw [Fintype.card_fin,Nat.cast_succ]
    unfold crossingCost B
    exact le_of_eq (by ring)

theorem Coherent.initial_mass (L : Q.Coherent C W D) (V : Q.Valid C) (H : C.Input)
    (HW : C.Complete W) (h0 : ∀ a b, pdist (W.previous 0) a b = 0)
    (hp : C.Passing W) (hv : C.Volume z) (hr : 0 < r) (ht : r ≤ t) (ht' : 1 ≤ t)
    (hb : ∀ y ∈ S, pdist (C.delta W N) x y ≤ 3*t) (hu : U ⊆ C.labels.labels)
    (hs : ∀ i ∈ U, C.labels.points i ⊆ S) (hz : ∀ i ∈ U, pdist (C.delta W N) x (z i) ≤ t)
    (hd : ∀ i ∈ U, r ≤ size (C.delta W N) (C.labels.points i)) :
    ∑ i ∈ U, C.labels.mass i ≤ Q.initialCost C * C.K * t / r := by
  have hk := H.hk
  have hn := Q.initial_pos H
  have ht'' := zero_lt_one.trans_le ht'
  rcases le_or_gt r 1 with hl|hl
  · have hh := ball_mass hv H HW hp hu ht' hz
    exact (hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ (Q.crossingCost C)) hk.le) ht''.le)).trans
        (le_div_self (by positivity : 0 ≤ Q.initialCost C*C.K*t) hr hl)
  · exact (L.crossing V H HW h0 hl ht hb hu hs hd).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hk.le) ht''.le) hr.le)

end KiwiLean.R412.Bump.Charts
