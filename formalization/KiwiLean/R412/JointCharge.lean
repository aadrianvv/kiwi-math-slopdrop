import KiwiLean.R412.ClockCharge

/-!
# R412: the large-window joint payment

All descendants of the same ancestor use the *same* extra variable
in their path minimum. The LP diameter inequality therefore pays for
the entire group, not each descendant. If there is no relevant
ancestor the base diameter constraint suffices instead.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump.Clock
open Parameters

variable {X I : Type*} {M N m h j : ℕ} {C : Clock X I M N m}
  {W : History X M} {S : Finset X} {R t : ℝ} {U : Finset I}

theorem budget.charge {f : X → X → ℝ} {s b : ℝ} (hb : C.budget f (b/s))
    (hU : U ⊆ C.labels.labels) (hR : 0 < R) (hs : 0 < s)
    (he : ∀ i ∈ U, ∃ l ∈ C.labels.points i, ∃ r ∈ C.labels.points i, R/s ≤ f l r) :
    ∑ i ∈ U, C.labels.mass i ≤ b/R := by
  obtain ⟨d,hd,hf,hb⟩ := hb
  have hh : (∑ i ∈ U, C.labels.mass i)*(R/s) ≤ b/s := by
    rw [sum_mul]
    refine le_trans (sum_le_sum (g := fun i => C.labels.mass i * d i) ?_) ?_
    · intro i hi
      obtain ⟨l,hl,r,hr,he'⟩ := he i hi
      exact mul_le_mul_of_nonneg_left (he'.trans (hf i (hU hi) l hl r hr)) (C.labels.nonnegative _ (hU hi))
    · exact (sum_le_sum_of_subset_of_nonneg hU
        (fun i hi _ => mul_nonneg (C.labels.nonnegative i hi) (hd i hi))).trans hb
  rw [← mul_div_assoc] at hh
  exact (le_div_iff₀ hR).mpr ((div_le_div_iff_of_pos_right hs).mp hh)

variable [Fintype X] [DecidableEq X]

theorem Input.base_charge (H : C.Input) (hh : h ≤ N) (hU : U ⊆ C.labels.labels)
    (hR : 0 < R) (he : ∀ i ∈ U, C.hit W h S R i) :
    ∑ i ∈ U, C.labels.mass i ≤ 4*C.K*C.s 0/R := by
  apply (H.base_pay h hh).charge hU hR (H.hs h hh)
  intro i hi
  obtain ⟨k,l,r,f,hj⟩ := he i hi
  have hd : R/C.s h ≤ pdist ((C.level W h).path k.1) l r :=
    hj.2.2.distance (H.scales hh).theta_pos.le (H.hs h hh)
  exact ⟨l,hj.2.2.src,r,hj.2.2.dst,hd.trans (C.data.path_base _ hh l r)⟩

theorem Input.joint_charge (H : C.Input) (hh : h ≤ N) (hj : j < h)
    (hU : U ⊆ C.labels.labels) (hR : 0 < R) (a : Cell X M)
    (he : ∀ i ∈ U, ∃ k l r f, C.Charged W h S R i k l r f ∧ W.tower.ancestor h k.1 (j+1) = a) :
    ∑ i ∈ U, C.labels.mass i ≤ 4*C.K*C.s j/R := by
  apply (H.extra_pay h hh j hj (W.tower.seed (j+1) a)).charge hU hR (H.hs h hh)
  intro i hi
  obtain ⟨k,l,r,f,hc,ha⟩ := he i hi
  have hd : R/C.s h ≤ pdist ((C.level W h).path k.1) l r :=
    hc.2.2.distance (H.scales hh).theta_pos.le (H.hs h hh)
  refine ⟨l,hc.2.2.src,r,hc.2.2.dst,hd.trans ?_⟩
  have ht := C.data.path_extra (W.tower.centres h k.1 W.tower.fallback) hh hj l r
  have hz : W.tower.centres h k.1 W.tower.fallback j = W.tower.seed (j+1) a := by
    rw [Tower.centres,ite_eq_left hj,ha]
  rw [hz] at ht
  exact ht

theorem Input.ancestor_charge (H : C.Input) (HW : C.Complete W) (hh : h ≤ N) (hj : j < h)
    (hU : U ⊆ C.labels.labels) (hR : 0 < R) {x : X}
    (hb : ∀ y ∈ S, pdist (C.delta W N) x y ≤ 3*t) (hp : 3*t ≤ C.u j/(8*M))
    (he : ∀ i ∈ U, C.hit W h S R i) :
    ∑ i ∈ U, C.labels.mass i ≤ (M*M:ℕ) * (4*C.K*C.s j/R) := by
  let : Nonempty X := ⟨W.tower.fallback⟩
  let : Nonempty (Fin M) := ⟨⟨0,H.hm⟩⟩
  unfold hit at he
  choose! k l r f hk using he
  have hs := H.hs j (hj.le.trans hh)
  have hc := H.hk
  apply group_sum (a := fun i => W.tower.ancestor h (k i).1 (j+1))
    (by positivity) (HW.active_ancestors (hj.trans_le hh) hb hp)
    (fun i hi => (hk i hi).ancestor_key H HW hh hR hj)
  intro a _ V hv ha
  exact H.joint_charge hh hj (hv.trans hU) hR a
    (fun i hi => ⟨_,_,_,_,hk i (hv hi),ha i hi⟩)

end KiwiLean.R412.Bump.Clock
